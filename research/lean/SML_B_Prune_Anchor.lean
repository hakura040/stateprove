import Std.Tactic

/-!
# When the pruned search of OP-88 can be independent of the bound `M` (OP-117): never while two fixed values enclose the state

OP-117 (B-2, the continuation of OP-88): is there a condition
under which the search that keeps only the states maximal under the domination of gaps (`Dom`, `SML_B_Gap_Order.lean`, `pruned_exact`)
has a size independent of the bound `M` of the jumps? `SML_B_Prune_Size.lean` showed that it is not for the chain `0 ≤ a ≤ b ≤ M`.
Here the reason in general, and why the obvious repair is wrong.

* `dom_eq_of_anchors`: let `lo` and `hi` be indices whose values are fixed (the numbers `0` and `M` of the model: the same in every
  state) and let every value of a state lie between them. Then `Dom s t` implies `s = t`: from `s lo ≤ s i`, `s i - s lo ≤ t i - t lo`,
  so `s i ≤ t i`; from `s i ≤ s hi`, `s hi - s i ≤ t hi - t i`, so `t i ≤ s i`. This holds for any number of counters and any rules.
* `cover_contains`: so a set of reachable states that dominates every reachable state (what the pruned search keeps) contains every
  reachable state. Pruning by domination removes nothing, and its size is that of the reachable set: independent of `M` only when the
  reachable set itself is.
* Dropping `M` from the domination is not sound (`drop_bound_unsound`): with the rules `b := v` for `b ≤ v ≤ M` and `a := v` for
  `a ≤ v ≤ b` and `M = 5`, the state `(a, b) = (1, 2)` is dominated (over the values `0, a, b`) by `(3, 5)`; `(1, 2)` reaches the bad
  set `b - a ≥ 3` (jump `b` to `5`), `(3, 5)` never does (`from_35_safe`). The rules read `M`, so `M` must be an index of the domination
  (`dom_simulation` of `SML_B_Gap_Order.lean` needs it), and then `dom_eq_of_anchors` applies.

The answer to OP-117: a condition that makes the forward pruned search independent of `M` for jumps bounded by `M` from a fixed lower
value cannot exist beyond the reachable set being independent of `M`; what is independent of `M` is the backward search over the gaps with
`M` left as a parameter (the basis of `math/tests/b-prune-size.py`, Abdulla et al. 1996).

Known or new: known (forward search of well-structured systems is not bounded; the backward search is the decision method). The
statement `dom_eq_of_anchors` for the domination of gaps is an application.
-/

namespace SML.B.PruneAnchor

/-- The domination of gaps (as in `SML_B_Gap_Order.lean`). -/
def Dom {ι : Type} (s t : ι → Int) : Prop := ∀ i j, s i ≤ s j → s j - s i ≤ t j - t i

/-- **Two fixed values that enclose the state make the domination an equality.** -/
theorem dom_eq_of_anchors {ι : Type} (lo hi : ι) (s t : ι → Int)
    (hlo : s lo = t lo) (hhi : s hi = t hi)
    (hs : ∀ i, s lo ≤ s i ∧ s i ≤ s hi) (h : Dom s t) : s = t := by
  funext i
  have h1 := h lo i (hs i).1
  have h2 := h i hi (hs i).2
  omega

/-- What a pruned search keeps contains every reachable state. -/
theorem cover_contains {ι : Type} (lo hi : ι) (Reach : (ι → Int) → Prop) (L H : Int)
    (hanch : ∀ s, Reach s → s lo = L ∧ s hi = H ∧ ∀ i, s lo ≤ s i ∧ s i ≤ s hi)
    (S : (ι → Int) → Prop) (hS : ∀ s, S s → Reach s)
    (cover : ∀ t, Reach t → ∃ s, S s ∧ Dom t s) : ∀ t, Reach t → S t := by
  intro t ht
  obtain ⟨s, hs, hd⟩ := cover t ht
  obtain ⟨a1, a2, a3⟩ := hanch t ht
  obtain ⟨b1, b2, _⟩ := hanch s (hS s hs)
  have := dom_eq_of_anchors lo hi t s (by omega) (by omega) a3 hd
  rw [this]; exact hs

/-! ## Dropping the bound from the domination is not sound -/

/-- The jumps of `SML_B_Prune_Size.lean` with the bound `M`, from any start. -/
inductive Reach (M : Int) (start : Int × Int) : Int × Int → Prop
  | init : Reach M start start
  | jumpB (a b v : Int) : Reach M start (a, b) → b ≤ v → v ≤ M → Reach M start (a, v)
  | jumpA (a b v : Int) : Reach M start (a, b) → a ≤ v → v ≤ b → Reach M start (v, b)

/-- The values `0, a, b` (without `M`). -/
def vals3 (s : Int × Int) : Fin 3 → Int
  | 0 => 0
  | 1 => s.1
  | 2 => s.2

def Bad (s : Int × Int) : Prop := 3 ≤ s.2 - s.1

theorem dom_12_35 : Dom (vals3 (1, 2)) (vals3 (3, 5)) := by
  unfold Dom; decide

theorem from_12_bad : Reach 5 (1, 2) (1, 5) ∧ Bad (1, 5) :=
  ⟨Reach.jumpB 1 2 5 Reach.init (by omega) (by omega), by simp [Bad]⟩

theorem from_35_inv : ∀ s, Reach 5 (3, 5) s → 3 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 = 5 := by
  intro s h
  induction h with
  | init => simp
  | jumpB a b v _ h1 h2 ih => simp only at ih ⊢; omega
  | jumpA a b v _ h1 h2 ih => simp only at ih ⊢; omega

theorem from_35_safe : ∀ s, Reach 5 (3, 5) s → ¬ Bad s := by
  intro s h hb
  have := from_35_inv s h
  simp only [Bad] at hb
  omega

/-- A domination without `M` would drop `(1, 2)` for `(3, 5)` and lose the bad state. -/
theorem drop_bound_unsound :
    Dom (vals3 (1, 2)) (vals3 (3, 5)) ∧ (∃ s, Reach 5 (1, 2) s ∧ Bad s) ∧ ∀ s, Reach 5 (3, 5) s → ¬ Bad s :=
  ⟨dom_12_35, ⟨(1, 5), from_12_bad⟩, from_35_safe⟩

end SML.B.PruneAnchor
