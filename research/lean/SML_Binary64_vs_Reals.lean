import Std.Tactic

/-!
# Replacing binary64 by exact reals does not prove safety

The implication "safe with exact reals ⟹ safe with
binary64" is false in general, and so is its converse. Both are shown here by computation, on a small language of guards (literals,
addition, the comparison `!=`) whose `Bad` is reached when the guard is true (the shape of `benchmarks/numeric/models/Float.dpp` and
`Big.dpp`).

binary64 is modelled without `Float` (opaque in the kernel): a positive value is a dyadic `num / 2^p`, and `fl` rounds a positive
rational to the nearest value with a 53-bit significand, ties to even (IEEE 754 roundTiesToEven), in the normal range. Only positive
normal values occur below; subnormals, overflow and signs are not needed for the two counterexamples. The values agree with JavaScript
(`math/tests/binary64-vs-reals.cjs` compares `fl` with the bits of the engine's numbers).

* `exact_safe_float_unsafe`: `0.1 + 0.2 != 0.3` is false with exact reals (safe) and true in binary64 (`Bad` reached). So
  `not_sound`: ¬ (∀ g, safe with exact reals → safe in binary64).
* `float_safe_exact_unsafe`: `2^53 + 1 != 2^53` is true with exact reals and false in binary64 (2^53 + 1 rounds to 2^53). So
  `not_complete`: ¬ (∀ g, safe in binary64 → safe with exact reals).

What does carry over is a margin (`SML_TRIZ_Substitutes.lean`, `robust_run`): when each comparison of the run keeps a distance larger
than the rounding error, both readings decide it alike.
-/

namespace SML.Binary64

/-- floor (log2 n) for n ≥ 1 (fuel: enough for the numbers below). -/
def lg : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else lg f (n / 2) + 1

/-- the least t with n * 2^t ≥ d (n ≥ 1). -/
def up : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, t => t
  | f + 1, n, d, t => if d ≤ n * 2 ^ t then t else up f n d (t + 1)

/-- floor (log2 (n / d)) for n, d ≥ 1. -/
def flog (n d : Nat) : Int := if d ≤ n then (lg 2048 (n / d) : Int) else if d ≤ n * 2 ^ (up 2048 n d 0) ∧ n * 2 ^ (up 2048 n d 0) < 2 * d then -((up 2048 n d 0 : Nat) : Int) else -((up 2048 n d 0 : Nat) : Int) - 1

/-- n / d rounded to an integer, ties to even. -/
def rneInt (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r < d then q else if 2 * r > d then q + 1 else if q % 2 = 0 then q else q + 1

/-- A non-negative dyadic number `num / 2^p`. -/
structure Dy where
  num : Nat
  p : Nat
  deriving DecidableEq

/-- The binary64 value nearest to n / d (n, d ≥ 1, normal range): a significand of 53 bits, ties to even. -/
def fl (n d : Nat) : Dy :=
  let k := flog n d - 52   -- the unit of the last place is 2^k
  if k < 0 then
    let p := (-k).toNat
    ⟨rneInt (n * 2 ^ p) d, p⟩
  else
    ⟨rneInt n (d * 2 ^ k.toNat) * 2 ^ k.toNat, 0⟩

/-- Exact operations on dyadics. -/
def Dy.add (a b : Dy) : Dy := ⟨a.num * 2 ^ b.p + b.num * 2 ^ a.p, a.p + b.p⟩
def Dy.eq (a b : Dy) : Bool := a.num * 2 ^ b.p == b.num * 2 ^ a.p
def Dy.round (a : Dy) : Dy := fl a.num (2 ^ a.p)

/-- The guards: positive literals n / d, addition, and the comparison `!=` (the transition to `Bad` taken when true). -/
inductive Expr where
  | lit (n d : Nat)
  | add (a b : Expr)

structure Guard where
  lhs : Expr
  rhs : Expr

/-- Exact rationals: n / d as a pair, compared by cross multiplication. -/
def evalQ : Expr → Nat × Nat
  | .lit n d => (n, d)
  | .add a b => let x := evalQ a; let y := evalQ b; (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

/-- binary64: every literal and every sum rounded (as V53 and V54 compute). -/
def evalF : Expr → Dy
  | .lit n d => fl n d
  | .add a b => (Dy.add (evalF a) (evalF b)).round

def badQ (g : Guard) : Bool := let x := evalQ g.lhs; let y := evalQ g.rhs; !(x.1 * y.2 == y.1 * x.2)
def badF (g : Guard) : Bool := !(Dy.eq (evalF g.lhs) (evalF g.rhs))

def SafeExact (g : Guard) : Prop := badQ g = false
def SafeFloat (g : Guard) : Prop := badF g = false

/-- `x + 0.2 != 0.3` with `x = 0.1` (benchmarks/numeric/models/Float.dpp). -/
def floatDpp : Guard := ⟨.add (.lit 1 10) (.lit 2 10), .lit 3 10⟩

/-- `x + 1 != x` with `x = 2^53` (benchmarks/numeric/models/Big.dpp). -/
def bigDpp : Guard := ⟨.add (.lit 9007199254740992 1) (.lit 1 1), .lit 9007199254740992 1⟩

/-- The binary64 numbers of the literals are the ones of IEEE 754 (checked against JavaScript in math/tests). -/
theorem fl_tenth : fl 1 10 = ⟨7205759403792794, 56⟩ := by decide
theorem fl_fifth : fl 2 10 = ⟨7205759403792794, 55⟩ := by decide
theorem fl_three_tenths : fl 3 10 = ⟨5404319552844595, 54⟩ := by decide

theorem exact_safe_float_unsafe : SafeExact floatDpp ∧ ¬ SafeFloat floatDpp := by
  unfold SafeExact SafeFloat; constructor
  · decide
  · decide

theorem float_safe_exact_unsafe : SafeFloat bigDpp ∧ ¬ SafeExact bigDpp := by
  unfold SafeExact SafeFloat; constructor
  · decide
  · decide

/-- Safety shown with exact reals does not give safety in binary64. -/
theorem not_sound : ¬ (∀ g, SafeExact g → SafeFloat g) :=
  fun h => exact_safe_float_unsafe.2 (h _ exact_safe_float_unsafe.1)

/-- Nor the other way: a failure with exact reals need not be one in binary64 (a counterexample of exact reals is not one of V53). -/
theorem not_complete : ¬ (∀ g, SafeFloat g → SafeExact g) :=
  fun h => float_safe_exact_unsafe.2 (h _ float_safe_exact_unsafe.1)

end SML.Binary64
