import Std.Tactic

/-!
# When `==` and `!=` between reals mean what the model says

Until now `f117 verify` only warned that `==` and `!=` between reals are fragile (`0.1 + 0.2 != 0.3` is true in binary64,
`SML_Binary64_vs_Reals.lean`). The warning can be replaced by a decision in three cases, and the fourth shows why no more is possible.

* **No margin for `==` (`eq_never_robust`).** The margin argument that makes `<` safe (`SML_TRIZ_Substitutes.lean`, `robust_run`)
  cannot make `==` safe: at exact equality, a value moved by any error `ε > 0` changes the answer. So `==` between rounded values can
  only be trusted when no rounding happened (A, B) or when it is replaced by a comparison with a tolerance (D).
* **A. Exact on a grid (`exact_on_grid`, `eq_agrees`).** Values are multiples of one unit `u` (`2^-p` for binary64; the literals
  `0.5`, `0.25`, `3` are such multiples, `0.1` is not). An expression of `+`, `-`, unary `-` whose every intermediate result is at most
  `M` units in absolute value is computed without rounding by any rounding that leaves representable values alone (IEEE 754 rounds a
  representable value to itself; every `k · 2^-p` with `|k| ≤ 2^53` is representable in the normal and subnormal range). Then `==`
  in binary64 decides as `==` on the exact values.
* **Checked at run time (`exact_of_no_round`).** Each operation compared with the exact result of the operands binary64 had:
  when none rounded, the computed value is the exact one, with no bound (what `f117 verify` checks on every reached step, OP-105).
* **B. No rounding on the reached steps (`reach_eq`).** If at every configuration the binary64 semantics reaches, no operation of
  any step rounds, the binary64 semantics and the exact semantics reach the same configurations: every verdict (and every `==`)
  holds for both.
* **C. Integers in units (`scaled_eq`).** A model with decimal literals of at most `d` digits, rewritten with `int` in units of
  `10^-d`, computes the exact value times `10^d` (linearity) and compares as the exact values do; V53's integers are exact while
  they are safe (outside, `GUARD_EVALUATION_ERROR`). This is the rewrite to suggest when A fails because of `0.1`.
* **D. A tolerance (`tol_agrees`).** `abs(a - b) <= tol` in binary64 decides as on the exact values when the exact difference keeps a
  distance larger than the error `ε` from `±tol`.

The values are integers here: units of the grid (A, C) or of the smallest error considered (D).
-/

namespace SML.RealEq

/-! ## No margin for `==` -/

/-- At exact equality (`d = 0`) the value `ε` is within `ε` of it and decides `==` the other way. -/
theorem eq_never_robust (ε : Int) (hε : 0 < ε) : ∃ dF : Int, dF - 0 ≤ ε ∧ 0 - dF ≤ ε ∧ ((dF = 0) ↔ ¬ ((0 : Int) = 0)) :=
  ⟨ε, by omega, by omega, ⟨fun h => by omega, fun h => absurd rfl h⟩⟩

/-! ## A. Exact on a grid -/

/-- Expressions of reals in units of the grid: literals (`k` units), variables, `+`, `-`, unary `-`. -/
inductive E where
  | lit (k : Int)
  | var (i : Nat)
  | add (a b : E)
  | sub (a b : E)
  | neg (a : E)

/-- The exact value, in units. -/
def ev (env : Nat → Int) : E → Int
  | .lit k => k
  | .var i => env i
  | .add a b => ev env a + ev env b
  | .sub a b => ev env a - ev env b
  | .neg a => - ev env a

/-- The computed value: every literal and every result rounded by `rnd` (binary64: to the nearest representable value). -/
def evR (rnd : Int → Int) (env : Nat → Int) : E → Int
  | .lit k => rnd k
  | .var i => env i
  | .add a b => rnd (evR rnd env a + evR rnd env b)
  | .sub a b => rnd (evR rnd env a - evR rnd env b)
  | .neg a => - evR rnd env a

/-- A bound on the absolute value, from bounds `B i` of the variables. -/
def bound (B : Nat → Int) : E → Int
  | .lit k => if 0 ≤ k then k else -k
  | .var i => B i
  | .add a b => bound B a + bound B b
  | .sub a b => bound B a + bound B b
  | .neg a => bound B a

/-- Every literal and every intermediate result within `M` units. -/
def Fits (M : Int) (B : Nat → Int) : E → Prop
  | .lit k => -M ≤ k ∧ k ≤ M
  | .var _ => True
  | .add a b => Fits M B a ∧ Fits M B b ∧ bound B a + bound B b ≤ M
  | .sub a b => Fits M B a ∧ Fits M B b ∧ bound B a + bound B b ≤ M
  | .neg a => Fits M B a

theorem ev_bound (B : Nat → Int) (env : Nat → Int) (henv : ∀ i, -B i ≤ env i ∧ env i ≤ B i) :
    ∀ e, -bound B e ≤ ev env e ∧ ev env e ≤ bound B e := by
  intro e
  induction e with
  | lit k => simp only [bound, ev]; split <;> omega
  | var i => exact henv i
  | add a b iha ihb => simp only [bound, ev]; omega
  | sub a b iha ihb => simp only [bound, ev]; omega
  | neg a ih => simp only [bound, ev]; omega

/-- No rounding happens: the computed value is the exact one. -/
theorem exact_on_grid (rnd : Int → Int) (M : Int) (hr : ∀ k, -M ≤ k → k ≤ M → rnd k = k)
    (B : Nat → Int) (env : Nat → Int) (henv : ∀ i, -B i ≤ env i ∧ env i ≤ B i) :
    ∀ e, Fits M B e → evR rnd env e = ev env e := by
  intro e
  induction e with
  | lit k => intro h; exact hr k h.1 h.2
  | var i => intro _; rfl
  | add a b iha ihb =>
    intro ⟨ha, hb, hm⟩
    have ba := ev_bound B env henv a; have bb := ev_bound B env henv b
    simp only [evR, ev]; rw [iha ha, ihb hb]; exact hr _ (by omega) (by omega)
  | sub a b iha ihb =>
    intro ⟨ha, hb, hm⟩
    have ba := ev_bound B env henv a; have bb := ev_bound B env henv b
    simp only [evR, ev]; rw [iha ha, ihb hb]; exact hr _ (by omega) (by omega)
  | neg a ih => intro h; simp only [evR, ev]; rw [ih h]

/-- `==` (and so `!=`) computed decides as on the exact values. -/
theorem eq_agrees (rnd : Int → Int) (M : Int) (hr : ∀ k, -M ≤ k → k ≤ M → rnd k = k)
    (B : Nat → Int) (env : Nat → Int) (henv : ∀ i, -B i ≤ env i ∧ env i ≤ B i) (a b : E)
    (ha : Fits M B a) (hb : Fits M B b) : (evR rnd env a = evR rnd env b) ↔ (ev env a = ev env b) := by
  rw [exact_on_grid rnd M hr B env henv a ha, exact_on_grid rnd M hr B env henv b hb]

/-- Without the bound the statement fails: a rounding that moves one value (as binary64 moves `2^53 + 1`) makes `!=` false. -/
theorem fits_needed : ∃ (rnd : Int → Int) (env : Nat → Int), (∀ k, -2 ≤ k → k ≤ 2 → rnd k = k) ∧
    evR rnd env (.add (.lit 2) (.lit 1)) = evR rnd env (.lit 2) ∧ ¬ (ev env (.add (.lit 2) (.lit 1)) = ev env (.lit 2)) :=
  ⟨fun k => if k = 3 then 2 else k, fun _ => 0, by intro k _ h; show (if k = 3 then 2 else k) = k; rw [if_neg (by omega)], by decide, by decide⟩

/-- (OP-105): the check made at run time. Each operation is checked against the operands binary64 actually had: the rounding
    left the result alone (`rnd r = r` for the computed `r`). No bound is needed: the check itself is the hypothesis. -/
def NoRound (rnd : Int → Int) (env : Nat → Int) : E → Prop
  | .lit k => rnd k = k
  | .var _ => True
  | .add a b => NoRound rnd env a ∧ NoRound rnd env b ∧ rnd (evR rnd env a + evR rnd env b) = evR rnd env a + evR rnd env b
  | .sub a b => NoRound rnd env a ∧ NoRound rnd env b ∧ rnd (evR rnd env a - evR rnd env b) = evR rnd env a - evR rnd env b
  | .neg a => NoRound rnd env a

/-- When no operation rounded (each checked on its own operands), the computed value is the exact one. -/
theorem exact_of_no_round (rnd : Int → Int) (env : Nat → Int) : ∀ e, NoRound rnd env e → evR rnd env e = ev env e := by
  intro e
  induction e with
  | lit k => intro h; exact h
  | var i => intro _; rfl
  | add a b iha ihb =>
    intro ⟨ha, hb, hr⟩; simp only [evR, ev]; rw [hr, iha ha, ihb hb]
  | sub a b iha ihb =>
    intro ⟨ha, hb, hr⟩; simp only [evR, ev]; rw [hr, iha ha, ihb hb]
  | neg a ih => intro h; simp only [evR, ev]; rw [ih h]

/-! ## B. No rounding on the reached steps -/

/-- Two semantics of one model: binary64 (`stepF`) and exact (`stepE`); `noRound s e`: no operation of the step rounds. -/
structure Sem (S Ev : Type) where
  init : S
  stepF : S → Ev → S
  stepE : S → Ev → S
  noRound : S → Ev → Prop
  same : ∀ s e, noRound s e → stepF s e = stepE s e

inductive ReachF {S Ev : Type} (m : Sem S Ev) : S → Prop
  | init : ReachF m m.init
  | step {s} (e : Ev) : ReachF m s → ReachF m (m.stepF s e)

inductive ReachE {S Ev : Type} (m : Sem S Ev) : S → Prop
  | init : ReachE m m.init
  | step {s} (e : Ev) : ReachE m s → ReachE m (m.stepE s e)

/-- When no step from a configuration binary64 reaches rounds, both reach the same configurations. -/
theorem reach_eq {S Ev : Type} (m : Sem S Ev) (h : ∀ s e, ReachF m s → m.noRound s e) (s : S) :
    ReachF m s ↔ ReachE m s := by
  constructor
  · intro hs
    induction hs with
    | init => exact ReachE.init
    | step e hs ih => rw [m.same _ e (h _ e hs)]; exact ReachE.step e ih
  · intro hs
    induction hs with
    | init => exact ReachF.init
    | step e hs ih => rw [← m.same _ e (h _ e ih)]; exact ReachF.step e ih

/-- So a configuration (`Bad`, or one where a guard with `==` holds) is reached in binary64 exactly when it is with exact reals. -/
theorem same_verdict {S Ev : Type} (m : Sem S Ev) (h : ∀ s e, ReachF m s → m.noRound s e) (bad : S → Prop) :
    (∃ s, ReachF m s ∧ bad s) ↔ (∃ s, ReachE m s ∧ bad s) :=
  ⟨fun ⟨s, hs, hb⟩ => ⟨s, (reach_eq m h s).mp hs, hb⟩, fun ⟨s, hs, hb⟩ => ⟨s, (reach_eq m h s).mpr hs, hb⟩⟩

/-! ## C. Integers in units -/

def scale (c : Int) : E → E
  | .lit k => .lit (c * k)
  | .var i => .var i
  | .add a b => .add (scale c a) (scale c b)
  | .sub a b => .sub (scale c a) (scale c b)
  | .neg a => .neg (scale c a)

/-- The model in units computes the exact value times the unit factor (`c = 10^d`). -/
theorem scale_ev (c : Int) (env : Nat → Int) : ∀ e, ev (fun i => c * env i) (scale c e) = c * ev env e := by
  intro e
  induction e with
  | lit k => rfl
  | var i => rfl
  | add a b iha ihb => simp only [scale, ev, iha, ihb, Int.mul_add]
  | sub a b iha ihb => simp only [scale, ev, iha, ihb, Int.mul_sub]
  | neg a ih => simp only [scale, ev, ih, Int.mul_neg]

/-- `==` in units decides as on the exact values (`c > 0`). -/
theorem scaled_eq (c : Int) (hc : 0 < c) (env : Nat → Int) (a b : E) :
    ev (fun i => c * env i) (scale c a) = ev (fun i => c * env i) (scale c b) ↔ ev env a = ev env b := by
  rw [scale_ev, scale_ev]
  constructor
  · intro h; exact Int.eq_of_mul_eq_mul_left (by omega) h
  · intro h; rw [h]

/-! ## D. A tolerance -/

/-- `-tol ≤ d ≤ tol` (that is `abs(a - b) <= tol`) decides alike for the computed difference `dF` and the exact `dE` when `dE`
    keeps a distance larger than the error `ε` from `±tol`. -/
theorem tol_agrees (dF dE tol ε : Int) (hclose : dF - dE ≤ ε ∧ dE - dF ≤ ε)
    (hmargin : (-tol + ε ≤ dE ∧ dE ≤ tol - ε) ∨ tol + ε < dE ∨ dE < -tol - ε) :
    (-tol ≤ dF ∧ dF ≤ tol) ↔ (-tol ≤ dE ∧ dE ≤ tol) := by
  omega

end SML.RealEq
