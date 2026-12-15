import Std.Tactic

/-!
# Pruning by domination does not shrink the bounded jumps of OP-88 (B-2)

B-2 asked whether a search that keeps only the states maximal under the domination of
gaps (`Dom`, `SML_B_Gap_Order.lean`) has a size independent of the bound `M` of the jumps (`x + p ≤ M`). It does not.

The model: two counters `a`, `b` and the numbers `0` and `M`. The rule `JumpB` writes into `b` any `v` with `b ≤ v ≤ M`; the rule
`JumpA` writes into `a` any `v` with `a ≤ v ≤ b` (the two jumps of `SML_B_Gap_Order.lean`, with the bound). Both are gap-order rules.

* `reach_iff`: the reachable states are exactly `0 ≤ a ≤ b ≤ M`.
* `dom_eq_of_reach`: a reachable state dominated by a reachable state is equal to it. The gaps `a − 0`, `b − a`, `M − b` add up to
  `M` in both, and domination makes each gap at most the other's, so they are equal.
* `cover_contains`: so every set of reachable states that dominates every reachable state (what a pruned search must keep) contains
  every reachable state, that is every `0 ≤ a ≤ b ≤ M`: `(M + 1)(M + 2) / 2` states (counted in `math/tests/b-prune-size.py`). The
  pruning removes nothing, and the kept set grows with `M`.

With more counters in a chain `0 ≤ x₁ ≤ … ≤ x_k ≤ M` the same argument (the gaps add up to `M`) gives `C(M + k, k)` states. What does
not grow with `M` is the backward search from a bad set closed upwards (its minimal elements; `math/tests/b-prune-size.py` measures it).

Known or new: known (the forward search of a well-structured system is not bounded; the backward search of upward-closed sets is the
standard decision method, Abdulla et al. 1996, Finkel–Schnoebelen 2001). The explicit bound for OP-88 is an application.
-/

namespace SML.B.PruneSize

inductive Reach (M : Int) : Int × Int → Prop
  | init : Reach M (0, 0)
  | jumpB (a b v : Int) : Reach M (a, b) → b ≤ v → v ≤ M → Reach M (a, v)
  | jumpA (a b v : Int) : Reach M (a, b) → a ≤ v → v ≤ b → Reach M (v, b)

theorem reach_iff (M : Int) (hM : 0 ≤ M) (a b : Int) : Reach M (a, b) ↔ 0 ≤ a ∧ a ≤ b ∧ b ≤ M := by
  constructor
  · intro h
    generalize e : (a, b) = s at h
    induction h generalizing a b with
    | init => cases e; omega
    | jumpB a' b' v _ h1 h2 ih => cases e; have := ih a' b' rfl; omega
    | jumpA a' b' v _ h1 h2 ih => cases e; have := ih a' b' rfl; omega
  · rintro ⟨h1, h2, h3⟩
    exact Reach.jumpA 0 b a (Reach.jumpB 0 0 b Reach.init (by omega) h3) h1 h2

/-- The values `0, a, b, M` of a state. -/
def vals (M : Int) (s : Int × Int) : Fin 4 → Int
  | 0 => 0
  | 1 => s.1
  | 2 => s.2
  | 3 => M

/-- The domination of gaps (as in `SML_B_Gap_Order.lean`). -/
def Dom (s t : Fin 4 → Int) : Prop := ∀ i j, s i ≤ s j → s j - s i ≤ t j - t i

theorem dom_eq_of_reach (M : Int) (hM : 0 ≤ M) (s t : Int × Int) (hs : Reach M s) (ht : Reach M t)
    (h : Dom (vals M s) (vals M t)) : s = t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨a', b'⟩ := t
  have rs := (reach_iff M hM a b).mp hs
  have rt := (reach_iff M hM a' b').mp ht
  have g1 := h 0 1 (by simp [vals]; omega)
  have g2 := h 1 2 (by simp [vals]; omega)
  have g3 := h 2 3 (by simp [vals]; omega)
  simp [vals] at g1 g2 g3
  have : a = a' := by omega
  have : b = b' := by omega
  subst_vars; rfl

/-- A set that dominates every reachable state contains every reachable state. -/
theorem cover_contains (M : Int) (hM : 0 ≤ M) (S : List (Int × Int)) (hS : ∀ s ∈ S, Reach M s)
    (cover : ∀ t, Reach M t → ∃ s ∈ S, Dom (vals M t) (vals M s)) : ∀ t, Reach M t → t ∈ S := by
  intro t ht
  obtain ⟨s, hs, hd⟩ := cover t ht
  rw [dom_eq_of_reach M hM t s ht (hS s hs) hd]; exact hs

end SML.B.PruneSize
