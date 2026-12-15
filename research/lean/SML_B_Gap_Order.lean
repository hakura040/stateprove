import Std.Tactic

/-!
# Jumps chosen by the environment: the capped gaps are not a key, the domination of gaps is a sound pruning (OP-88)

An argument is copied into a variable (`items = n`), the
variables are compared with each other (`open ≤ items`), and a count moves by a jump the environment chooses (`x = x + p`, `x + p ≤ M`).
The proposed key was the order of the values with the gaps cut at a bound `C` (`min(gap, C)`).

1. **The capped gaps are not a key, for any bound** (`capped_key_misses`). Two jumps in sequence: first `b` jumps to any value at or
   above itself, then `a` jumps to any value between itself and `b`. The bad state has `a ≥ K` and `b - a ≥ K` (both gaps at the
   bound). Its key is reachable: `b = 2K`, then `a = K`. A search that keeps one state per key of capped differences, and from each kept
   state fires representatives that meet every class of successor from that state, can keep `b = K` for the class "`b` at least `K`",
   and then never meets the bad key: from `b = K` no jump of `a` makes both gaps reach `K`. So a search over this key answers PASS
   where the model fails. The reason is general: the number of integers in a gap decides which values can be put inside it, and putting
   a value inside a gap halves it, so no bound on the gaps is kept by the steps.
2. **The domination of gaps** (`Dom s t`: every non-negative difference `s j - s i` is at most `t j - t i`; it keeps the order of the
   values with their ties, `dom_order`, `dom_eq`) **is a simulation for gap-order rules** (`dom_step`). A gap-order rule has a guard
   that is a conjunction of atoms `s j - s i ≥ c` with `c ≥ 0` (every comparison of two variables, strict or not, and its negation, is
   of this form, and equalities are two atoms; numbers of the model are variables that no rule writes), and writes into one variable
   any value `v` with `v - s p ≥ c` and `s q - v ≥ c` (`c ≥ 0`) for some given variables: the jump `x' ∈ [x, M]`, the copy of a
   variable, a copied argument compared with variables. The answer from the larger state puts the new value at the same distance above
   the nearest smaller value (`dom_insert`).
3. **The pruning** (`pruned_exact`). A search may drop a state that is dominated by a state it keeps. For a bad set closed upwards under
   `Dom` (a positive combination of gap-order atoms, any combination of order relations), the kept states hold a bad state exactly when a
   reachable state is bad. This replaces the wrong key of 1: equal states are merged, dominated states are dropped.

Known or new:
* The systems of 2 are gap-order constraint systems (Revesz 1993, "A closed form evaluation for Datalog queries with integer (gap)-order
  constraints"; Bozzelli and Pinchinat 2012/2014, "Verification of gap-order constraint abstractions of counter systems"). That `Dom`
  is a simulation and a well-quasi-order (Dickson's lemma over the gaps of each order type) and that backward reachability terminates
  for upward-closed sets is the theory of well-structured transition systems (Abdulla et al. 1996; Finkel and Schnoebelen 2001). So 2
  and 3 are known; their use here is an application of a known method.
* That no finite bisimulation exists for integer gap orders is known in that literature; the explicit counterexample 1 against the key
  proposed for OP-88 is an application.
* Not claimed: the termination of a forward search with this pruning (a count that jumps upwards without bound makes an infinite chain
  of states, each dominating the earlier ones).
-/

namespace SML.B.GapOrder

/-! ## 1. The capped gaps are not a key -/

/-- The difference cut at `K` on both sides. -/
def cap (K : Int) (d : Int) : Int := if K < d then K else if d < -K then -K else d

/-- Two counters `a`, `b` (and the number `0`), and the phase `f`. -/
structure St where
  a : Int
  b : Int
  f : Nat
deriving DecidableEq

/-- Phase 0: `b` jumps to any `v ≥ b`. Phase 1: `a` jumps to any `v` with `a ≤ v ≤ b`. Phase 2: nothing. -/
def step (s : St) (v : Int) : Option St :=
  if s.f = 0 ∧ s.b ≤ v then some ⟨s.a, v, 1⟩
  else if s.f = 1 ∧ s.a ≤ v ∧ v ≤ s.b then some ⟨v, s.b, 2⟩
  else none

/-- The key: all differences of `0`, `a`, `b` cut at `K`, and the phase. -/
def key (K : Int) (s : St) : Int × Int × Int × Nat := (cap K s.a, cap K s.b, cap K (s.b - s.a), s.f)

inductive Reach : St → Prop
  | init : Reach ⟨0, 0, 0⟩
  | step (s : St) (v : Int) (s' : St) : Reach s → step s v = some s' → Reach s'

theorem cap_min (K v : Int) (hK : 1 ≤ K) : cap K (if K < v then K else v) = cap K v := by
  by_cases hv : K < v
  · rw [if_pos hv]; unfold cap; rw [if_neg (Int.lt_irrefl K), if_neg (by omega), if_pos hv]
  · rw [if_neg hv]

/-- The kept states: the start, `(0, j)` in phase 1 and `(i, j)` in phase 2 for `0 ≤ i ≤ j ≤ K`. -/
def Kept (K : Int) (s : St) : Prop :=
  (s.a = 0 ∧ s.b = 0 ∧ s.f = 0) ∨ (s.a = 0 ∧ 0 ≤ s.b ∧ s.b ≤ K ∧ s.f = 1) ∨ (0 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ K ∧ s.f = 2)

/-- The representatives fired from a kept state: in phase 0 the values `0 … K` of `b` (one per class of `cap K b`; the class "at least
    `K`" by `K`), in phase 1 the values `0 … b` of `a`, exactly. -/
def Rep (K : Int) (s : St) (w : Int) : Prop :=
  (s.f = 0 ∧ 0 ≤ w ∧ w ≤ K) ∨ (s.f = 1 ∧ 0 ≤ w ∧ w ≤ s.b)

theorem capped_key_misses (K : Int) (hK : 1 ≤ K) :
    -- the representatives of every kept state meet every class of successor from it
    (∀ s, Kept K s → ∀ v s', step s v = some s' → ∃ w, Rep K s w ∧ ∃ t', step s w = some t' ∧ key K t' = key K s') ∧
    -- the kept states are closed under the representative steps, and reachable
    (∀ s, Kept K s → ∀ w, Rep K s w → ∀ t', step s w = some t' → Kept K t') ∧
    (∀ s, Kept K s → Reach s) ∧
    -- a reachable state whose key no kept state has
    (Reach ⟨K, 2 * K, 2⟩ ∧ ∀ s, Kept K s → key K s ≠ key K ⟨K, 2 * K, 2⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs v s' hst
    unfold step at hst
    by_cases h0 : s.f = 0 ∧ s.b ≤ v
    · rw [if_pos h0] at hst
      cases hst
      have hb : s.b = 0 ∧ s.a = 0 := by unfold Kept at hs; omega
      refine ⟨if K < v then K else v, Or.inl ⟨h0.1, by split <;> omega, by split <;> omega⟩,
        ⟨s.a, if K < v then K else v, 1⟩, ?_, ?_⟩
      · unfold step; rw [if_pos ⟨h0.1, by split <;> omega⟩]
      · unfold key; dsimp only
        rw [hb.2, Int.sub_zero, Int.sub_zero, cap_min K v hK]
    · rw [if_neg h0] at hst
      by_cases h1 : s.f = 1 ∧ s.a ≤ v ∧ v ≤ s.b
      · rw [if_pos h1] at hst
        cases hst
        have ha : s.a = 0 := by unfold Kept at hs; omega
        refine ⟨v, Or.inr ⟨h1.1, by omega, h1.2.2⟩, _, ?_, rfl⟩
        unfold step; rw [if_neg h0, if_pos h1]
      · rw [if_neg h1] at hst; cases hst
  · intro s hs w hw t' hst
    unfold step at hst
    unfold Kept at hs ⊢; unfold Rep at hw
    by_cases h0 : s.f = 0 ∧ s.b ≤ w
    · rw [if_pos h0] at hst; cases hst; dsimp only; omega
    · rw [if_neg h0] at hst
      by_cases h1 : s.f = 1 ∧ s.a ≤ w ∧ w ≤ s.b
      · rw [if_pos h1] at hst; cases hst; dsimp only; omega
      · rw [if_neg h1] at hst; cases hst
  · intro s hs
    rcases s with ⟨a, b, f⟩
    unfold Kept at hs; simp only at hs
    have r1 : ∀ j, 0 ≤ j → Reach ⟨0, j, 1⟩ := fun j hj =>
      Reach.step _ j _ Reach.init (by unfold step; rw [if_pos ⟨rfl, by simp only; omega⟩])
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h1, _, rfl⟩ | ⟨h1, h2, _, rfl⟩
    · exact Reach.init
    · exact r1 b h1
    · exact Reach.step _ a _ (r1 b (by omega)) (by
        unfold step; rw [if_neg (by simp), if_pos ⟨rfl, by simp only; omega, by simp only; omega⟩])
  · refine ⟨?_, ?_⟩
    · have r1 : Reach ⟨0, 2 * K, 1⟩ :=
        Reach.step _ (2 * K) _ Reach.init (by unfold step; rw [if_pos ⟨rfl, by simp only; omega⟩])
      exact Reach.step _ K _ r1 (by
        unfold step; rw [if_neg (by simp), if_pos ⟨rfl, by simp only; omega, by simp only; omega⟩])
    · intro s hs he
      unfold key cap at he
      simp only [Prod.mk.injEq] at he
      unfold Kept at hs
      split at he <;> split at he <;> split at he <;> split at he <;> split at he <;> split at he <;> omega

/-! ## 2. The domination of gaps -/

section Dom

variable {ι : Type}

/-- `t` dominates `s`: every non-negative difference of `s` is at most the same difference of `t`. -/
def Dom (s t : ι → Int) : Prop := ∀ i j, s i ≤ s j → s j - s i ≤ t j - t i

theorem dom_refl (s : ι → Int) : Dom s s := fun _ _ _ => Int.le_refl _

theorem dom_trans {s t u : ι → Int} (h1 : Dom s t) (h2 : Dom t u) : Dom s u := by
  intro i j hij
  have a := h1 i j hij
  have b := h2 i j (by omega)
  omega

theorem dom_order {s t : ι → Int} (h : Dom s t) (i j : ι) : s i ≤ s j ↔ t i ≤ t j := by
  constructor
  · intro hij; have := h i j hij; omega
  · intro hij
    by_cases q : s i ≤ s j
    · exact q
    · have := h j i (by omega); omega

theorem dom_eq {s t : ι → Int} (h : Dom s t) (i j : ι) : s i = s j → t i = t j := by
  intro e
  have a := h i j (by omega)
  have b := h j i (by omega)
  omega

/-- A gap-order atom: `s j - s i ≥ c` with `c ≥ 0` (`c` a natural number). -/
structure Atom (ι : Type) where
  i : ι
  j : ι
  c : Nat

def Atom.holds (s : ι → Int) (g : Atom ι) : Prop := (g.c : Int) ≤ s g.j - s g.i

theorem dom_atom {s t : ι → Int} (h : Dom s t) (g : Atom ι) (hg : g.holds s) : g.holds t := by
  unfold Atom.holds at *
  have := h g.i g.j (by omega)
  omega

def write [DecidableEq ι] (s : ι → Int) (x : ι) (v : Int) : ι → Int := fun i => if i = x then v else s i

/-- A gap-order rule: a guard, the variable written, and the bounds of the new value: `v - s p ≥ c` (`lower`), `s q - v ≥ c`
    (`upper`). -/
structure Rule (ι : Type) where
  guard : List (Atom ι)
  x : ι
  lower : List (ι × Nat)
  upper : List (ι × Nat)

def Rule.Allows (r : Rule ι) (s : ι → Int) (v : Int) : Prop :=
  (∀ g ∈ r.guard, g.holds s) ∧ (∀ pc ∈ r.lower, (pc.2 : Int) ≤ v - s pc.1) ∧ (∀ qc ∈ r.upper, (qc.2 : Int) ≤ s qc.1 - v)

/-- A largest value of `f` among the elements of a list with a property. -/
theorem exists_argmax (f : ι → Int) (P : ι → Prop) [DecidablePred P] :
    ∀ l : List ι, (∃ p ∈ l, P p) → ∃ m ∈ l, P m ∧ ∀ p ∈ l, P p → f p ≤ f m
  | [], h => by obtain ⟨p, hp, _⟩ := h; simp at hp
  | a :: l, h => by
    by_cases hl : ∃ p ∈ l, P p
    · obtain ⟨m, hm, pm, hmax⟩ := exists_argmax f P l hl
      by_cases ha : P a ∧ f m < f a
      · refine ⟨a, List.mem_cons_self .., ha.1, fun p hp pp => ?_⟩
        rcases List.mem_cons.mp hp with e | e
        · subst e; omega
        · have := hmax p e pp; omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, pm, fun p hp pp => ?_⟩
        rcases List.mem_cons.mp hp with e | e
        · subst e
          by_cases q : f m < f p
          · exact absurd ⟨pp, q⟩ ha
          · omega
        · exact hmax p e pp
    · have pa : P a := by
        obtain ⟨p, hp, pp⟩ := h
        rcases List.mem_cons.mp hp with e | e
        · subst e; exact pp
        · exact absurd ⟨p, e, pp⟩ hl
      refine ⟨a, List.mem_cons_self .., pa, fun p hp pp => ?_⟩
      rcases List.mem_cons.mp hp with e | e
      · subst e; omega
      · exact absurd ⟨p, e, pp⟩ hl

/-- The answer from the dominating state: a value `w` for `t` such that the new states keep the domination, and `w` is at least as far
    from every variable as `v` is (`dom_insert`). -/
theorem dom_insert [DecidableEq ι] (all : List ι) (hall : ∀ i, i ∈ all) {s t : ι → Int} (h : Dom s t) (x : ι) (v : Int) :
    ∃ w, (∀ p, s p ≤ v → v - s p ≤ w - t p) ∧ (∀ q, v ≤ s q → s q - v ≤ t q - w) ∧ Dom (write s x v) (write t x w) := by
  -- first the two distance properties, then the domination of the new states from them
  suffices H : ∃ w, (∀ p, s p ≤ v → v - s p ≤ w - t p) ∧ (∀ q, v ≤ s q → s q - v ≤ t q - w) by
    obtain ⟨w, hlo, hup⟩ := H
    refine ⟨w, hlo, hup, ?_⟩
    intro i j hij
    unfold write at hij ⊢
    by_cases hi : i = x <;> by_cases hj : j = x
    · rw [if_pos hi, if_pos hj, if_pos hi, if_pos hj]; omega
    · rw [if_pos hi, if_neg hj] at hij; rw [if_pos hi, if_neg hj, if_pos hi, if_neg hj]; exact hup j hij
    · rw [if_neg hi, if_pos hj] at hij; rw [if_neg hi, if_pos hj, if_neg hi, if_pos hj]; exact hlo i hij
    · rw [if_neg hi, if_neg hj] at hij; rw [if_neg hi, if_neg hj, if_neg hi, if_neg hj]; exact h i j hij
  by_cases below : ∃ p ∈ all, s p ≤ v
  · -- the nearest smaller value, measured in `t`: the largest `t p + (v - s p)`
    obtain ⟨m, _, pm, hmax⟩ := exists_argmax (fun p => t p + (v - s p)) (fun p => s p ≤ v) all below
    refine ⟨t m + (v - s m), fun p hp => ?_, fun q hq => ?_⟩
    · have := hmax p (hall p) hp; simp only at this; omega
    · have := h m q (by omega); omega
  · -- every value is above `v`: the nearest larger value, measured in `t`: the smallest `t q - (s q - v)`
    have hx : ∃ p ∈ all, True := ⟨x, hall x, trivial⟩
    obtain ⟨m, _, _, hmax⟩ := exists_argmax (fun q => -(t q - (s q - v))) (fun _ => True) all hx
    refine ⟨t m - (s m - v), fun p hp => absurd ⟨p, hall p, hp⟩ below, fun q _ => ?_⟩
    have := hmax q (hall q) trivial; simp only at this; omega

/-- `Dom` is a simulation for a gap-order rule. -/
theorem dom_step [DecidableEq ι] (all : List ι) (hall : ∀ i, i ∈ all) {s t : ι → Int} (h : Dom s t) (r : Rule ι) (v : Int) (hv : r.Allows s v) :
    ∃ w, r.Allows t w ∧ Dom (write s r.x v) (write t r.x w) := by
  obtain ⟨w, hlo, hup, hd⟩ := dom_insert all hall h r.x v
  refine ⟨w, ⟨fun g hg => dom_atom h g (hv.1 g hg), fun pc hpc => ?_, fun qc hqc => ?_⟩, hd⟩
  · have := hv.2.1 pc hpc
    have := hlo pc.1 (by omega)
    omega
  · have := hv.2.2 qc hqc
    have := hup qc.1 (by omega)
    omega

/-! ## 3. The pruning -/

/-- A step of a set of rules. -/
def Step [DecidableEq ι] (R : List (Rule ι)) (s s' : ι → Int) : Prop := ∃ r ∈ R, ∃ v, r.Allows s v ∧ s' = write s r.x v

inductive GReach [DecidableEq ι] (init : (ι → Int) → Prop) (R : List (Rule ι)) : (ι → Int) → Prop
  | init (s : ι → Int) : init s → GReach init R s
  | step (s s' : ι → Int) : GReach init R s → Step R s s' → GReach init R s'

theorem dom_simulation [DecidableEq ι] (all : List ι) (hall : ∀ i, i ∈ all) (R : List (Rule ι)) {s t s' : ι → Int} (h : Dom s t)
    (hs : Step R s s') : ∃ t', Step R t t' ∧ Dom s' t' := by
  obtain ⟨r, hr, v, hv, rfl⟩ := hs
  obtain ⟨w, hw, hd⟩ := dom_step all hall h r v hv
  exact ⟨write t r.x w, ⟨r, hr, w, hw, rfl⟩, hd⟩

/-- The kept states of a search that drops dominated states: every initial state and every successor of a kept state is dominated by a
    kept state. Then every reachable state is. -/
theorem pruned_complete [DecidableEq ι] (all : List ι) (hall : ∀ i, i ∈ all) (init : (ι → Int) → Prop) (R : List (Rule ι))
    (E : (ι → Int) → Prop) (hinit : ∀ s, init s → ∃ t, E t ∧ Dom s t)
    (hclosed : ∀ t, E t → ∀ t', Step R t t' → ∃ u, E u ∧ Dom t' u) :
    ∀ s, GReach init R s → ∃ t, E t ∧ Dom s t := by
  intro s hs
  induction hs with
  | init s h => exact hinit s h
  | step s s' _ hst ih =>
    obtain ⟨t, ht, hd⟩ := ih
    obtain ⟨t', htt, hd'⟩ := dom_simulation all hall R hd hst
    obtain ⟨u, hu, hd''⟩ := hclosed t ht t' htt
    exact ⟨u, hu, dom_trans hd' hd''⟩

/-- For a bad set closed upwards under `Dom`, the kept (reachable) states hold a bad state exactly when a reachable state is bad. -/
theorem pruned_exact [DecidableEq ι] (all : List ι) (hall : ∀ i, i ∈ all) (init : (ι → Int) → Prop) (R : List (Rule ι))
    (E : (ι → Int) → Prop) (hinit : ∀ s, init s → ∃ t, E t ∧ Dom s t)
    (hclosed : ∀ t, E t → ∀ t', Step R t t' → ∃ u, E u ∧ Dom t' u) (sound : ∀ t, E t → GReach init R t)
    (bad : (ι → Int) → Prop) (up : ∀ s t, Dom s t → bad s → bad t) :
    (∃ s, GReach init R s ∧ bad s) ↔ (∃ t, E t ∧ bad t) := by
  constructor
  · rintro ⟨s, hs, hb⟩
    obtain ⟨t, ht, hd⟩ := pruned_complete all hall init R E hinit hclosed s hs
    exact ⟨t, ht, up s t hd hb⟩
  · rintro ⟨t, ht, hb⟩
    exact ⟨t, sound t ht, hb⟩

/-- Bad sets closed upwards: a gap-order atom, and any condition on the order of two variables (with its negation). -/
theorem up_atom (g : Atom ι) : ∀ s t : ι → Int, Dom s t → g.holds s → g.holds t := fun _ _ h hg => dom_atom h g hg

theorem up_order (i j : ι) : ∀ s t : ι → Int, Dom s t → ¬ (s i ≤ s j) → ¬ (t i ≤ t j) :=
  fun _ _ h hn ht => hn ((dom_order h i j).mpr ht)

end Dom

end SML.B.GapOrder
