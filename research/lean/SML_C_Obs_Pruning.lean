import Std.Tactic

/-!
# SML_C_Obs_Pruning.lean — OP-91 (Part 3): Solver-Call Reduction via Observation Reordering, Static Implication Pruning, and Parallel Hyperplane Families

Addresses the second half of OP-91 (reducing SMT solver calls in
`SML_Signature_Arguments.lean` / `sml-verify.js` cell search, where `Mix` took ~38,000 calls):

1. **Order Independence (`reorder_covers`)**:
   Reordering the list of boolean observations into any order (e.g., grouping parallel hyperplanes
   or sorting by variable support) preserves exact representative coverage (`Covers`).
2. **Zero-Solver Implication Pruning (`implied_true_prune`, `implied_false_prune`)**:
   Whenever a predicate `p` is statically implied (always `true` or always `false`) on the current
   region `dom`, skipping the opposite branch without invoking the SMT solver preserves full coverage.
3. **Parallel Hyperplane Family Linear Collapse (`parallel_sig_mem_monoProfiles`, `parallel_profiles_length`, `parallel_family_cover`)**:
   For `k` parallel hyperplanes `f(x) ≤ c₀, f(x) ≤ c₁, …, f(x) ≤ c_{k-1}` with sorted thresholds
   `c₀ ≤ c₁ ≤ … ≤ c_{k-1}` (such as a linear expression compared against multiple thresholds and
   overflow bounds `±M`):
   - every realizable signature belongs to the `k + 1` monotone step profiles `monoProfiles k`
     (`false^j ++ true^(k - j)`), collapsing `2^k` combinations to at most **`k + 1` cells**!
   - collecting one witness per non-empty interval `(-∞, c₀], (c₀, c₁], …, (c_{k-1}, +∞)` yields
     a complete representative cover for all `k` observations in `O(k)` solver calls!

Pure Lean 4.19.0 (`import Std.Tactic`, no Mathlib, zero `sorry`).
-/

namespace SML.C.ObsPruning

/-! ## Part 1: Observation Signatures, Order Independence, and Implication Pruning -/

/-- Signature (bit-vector) of `x` under a list of boolean observations `obs`. -/
def sigOf {A : Type} (obs : List (A → Bool)) (x : A) : List Bool :=
  obs.map (fun p => p x)

/-- `reps` is a complete representative cover of domain `dom` under observations `obs`. -/
def Covers {A : Type} (dom : A → Prop) (obs : List (A → Bool)) (reps : List A) : Prop :=
  (∀ r ∈ reps, dom r) ∧ (∀ x, dom x → ∃ r ∈ reps, sigOf obs x = sigOf obs r)

private theorem sigOf_eq_iff_pointwise {A : Type} (obs : List (A → Bool)) (x y : A) :
    sigOf obs x = sigOf obs y ↔ ∀ p ∈ obs, p x = p y := by
  induction obs with
  | nil => simp [sigOf]
  | cons p rest ih =>
    simp only [sigOf, List.map_cons, List.cons.injEq] at ih ⊢
    constructor
    · rintro ⟨hp, hrest⟩ q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hp
      · exact (ih.mp hrest) q hmem
    · intro hall
      exact ⟨hall p (by simp), ih.mpr (fun q hq => hall q (List.mem_cons_of_mem _ hq))⟩

/-- **Theorem 1 (`reorder_covers` — Search Order Independence)**:
If `obs2` contains the same observation predicates as `obs1` (in any order, even with duplicates
removed), any complete representative cover for `obs1` is also a complete cover for `obs2`! -/
theorem reorder_covers {A : Type} (dom : A → Prop) (obs1 obs2 : List (A → Bool)) (reps : List A)
    (hSub : ∀ p ∈ obs2, p ∈ obs1) (hCov : Covers dom obs1 reps) :
    Covers dom obs2 reps := by
  refine ⟨hCov.1, fun x hx => ?_⟩
  obtain ⟨r, hr, hsig⟩ := hCov.2 x hx
  refine ⟨r, hr, ?_⟩
  rw [sigOf_eq_iff_pointwise] at hsig ⊢
  intro p hp
  exact hsig p (hSub p hp)

/-- **Theorem 2a (`implied_true_prune` — Zero-Solver Pruning When `p` Is Always True)**:
If `p x = true` on all `x ∈ dom`, then a cover for `rest` is already a cover for `p :: rest`. -/
theorem implied_true_prune {A : Type} (dom : A → Prop) (p : A → Bool) (rest : List (A → Bool))
    (reps : List A) (hImp : ∀ x, dom x → p x = true) (hCov : Covers dom rest reps) :
    Covers dom (p :: rest) reps := by
  refine ⟨hCov.1, fun x hx => ?_⟩
  obtain ⟨r, hr, hsig⟩ := hCov.2 x hx
  refine ⟨r, hr, ?_⟩
  simp only [sigOf, List.map_cons]
  rw [hImp x hx, hImp r (hCov.1 r hr)]
  exact congrArg (true :: ·) hsig

/-- **Theorem 2b (`implied_false_prune` — Zero-Solver Pruning When `p` Is Always False)**:
If `p x = false` on all `x ∈ dom`, then a cover for `rest` is already a cover for `p :: rest`. -/
theorem implied_false_prune {A : Type} (dom : A → Prop) (p : A → Bool) (rest : List (A → Bool))
    (reps : List A) (hImp : ∀ x, dom x → p x = false) (hCov : Covers dom rest reps) :
    Covers dom (p :: rest) reps := by
  refine ⟨hCov.1, fun x hx => ?_⟩
  obtain ⟨r, hr, hsig⟩ := hCov.2 x hx
  refine ⟨r, hr, ?_⟩
  simp only [sigOf, List.map_cons]
  rw [hImp x hx, hImp r (hCov.1 r hr)]
  exact congrArg (false :: ·) hsig

/-! ## Part 2: Parallel Hyperplane Family Collapse (`2^k` → `k + 1` Cells) -/

/-- Sortedness of an ascending list of integer thresholds `c₀ ≤ c₁ ≤ …`. -/
inductive Sorted : List Int → Prop where
  | nil : Sorted []
  | single (c : Int) : Sorted [c]
  | cons {a b : Int} {rest : List Int} : a ≤ b → Sorted (b :: rest) → Sorted (a :: b :: rest)

/-- Parallel hyperplane observations `f(x) ≤ c` for each threshold `c ∈ cs`. -/
def parallelObs {A : Type} (f : A → Int) (cs : List Int) : List (A → Bool) :=
  cs.map (fun c x => decide (f x ≤ c))

/-- The `k + 1` monotone step profiles of length `k`:
`false` repeated `j` times followed by `true` repeated `k - j` times (`0 ≤ j ≤ k`). -/
def monoProfile (k j : Nat) : List Bool :=
  List.replicate j false ++ List.replicate (k - j) true

def monoProfiles (k : Nat) : List (List Bool) :=
  (List.range (k + 1)).map (monoProfile k)

/-- **Linear Cell Count (`parallel_profiles_length`)**:
There are exactly `k + 1` monotone profiles for `k` parallel hyperplanes (instead of `2^k`). -/
theorem parallel_profiles_length (k : Nat) : (monoProfiles k).length = k + 1 := by
  simp [monoProfiles]

private theorem all_true_of_sorted_le {A : Type} (f : A → Int) (x : A) :
    ∀ (cs : List Int), Sorted cs → (∀ c ∈ cs, f x ≤ c) →
      sigOf (parallelObs f cs) x = List.replicate cs.length true
  | [], _, _ => rfl
  | c :: rest, hS, hAll => by
    have hc : f x ≤ c := hAll c (by simp)
    have hSrest : Sorted rest := by
      cases hS with
      | single _ => exact Sorted.nil
      | cons _ h => exact h
    have ih := all_true_of_sorted_le f x rest hSrest (fun d hd => hAll d (List.mem_cons_of_mem _ hd))
    simp only [sigOf, parallelObs, List.map_map, List.map_cons, List.length_cons, List.replicate_succ,
      Function.comp_apply, decide_eq_true hc] at ih ⊢
    exact congrArg (true :: ·) ih

private theorem sorted_head_le_all {a : Int} :
    ∀ {cs : List Int}, Sorted (a :: cs) → ∀ c ∈ a :: cs, a ≤ c
  | [], _, c, hc => by
    have : c = a := by simpa using hc
    omega
  | b :: rest, hS, c, hc => by
    cases hS with
    | cons hab hSb =>
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact Int.le_refl _
      · have hbc := sorted_head_le_all hSb c hmem
        omega

/-- **Theorem 3 (`parallel_sig_mem_monoProfiles` — Monotone Collapse)**:
For ANY sorted list of `k` thresholds `cs` and ANY input `x`, the signature of `x` under the
`k` parallel hyperplanes `f(x) ≤ c_i` is one of the `k + 1` monotone profiles `monoProfiles cs.length`! -/
theorem parallel_sig_mem_monoProfiles {A : Type} (f : A → Int) (x : A) :
    ∀ (cs : List Int), Sorted cs →
      sigOf (parallelObs f cs) x ∈ monoProfiles cs.length := by
  intro cs hS
  suffices ∃ j, j ≤ cs.length ∧ sigOf (parallelObs f cs) x = monoProfile cs.length j by
    obtain ⟨j, hj, heq⟩ := this
    rw [heq]
    unfold monoProfiles
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  induction cs with
  | nil => exact ⟨0, Nat.le_refl 0, rfl⟩
  | cons c rest ih =>
    by_cases hle : f x ≤ c
    · -- f x ≤ c ≤ every element of c :: rest, so all entries are `true` (j = 0)
      have hall : ∀ d ∈ c :: rest, f x ≤ d := fun d hd =>
        Int.le_trans hle (sorted_head_le_all hS d hd)
      refine ⟨0, Nat.zero_le _, ?_⟩
      have ht := all_true_of_sorted_le f x (c :: rest) hS hall
      simpa [monoProfile] using ht
    · -- f x > c, so head is `false` and tail has index `j`, giving `j + 1`
      have hSrest : Sorted rest := by
        cases hS with
        | single _ => exact Sorted.nil
        | cons _ h => exact h
      obtain ⟨j, hj, htail⟩ := ih hSrest
      refine ⟨j + 1, by simp; omega, ?_⟩
      simp only [sigOf, parallelObs, List.map_map, List.map_cons, Function.comp_apply,
        decide_eq_false hle]
      simp only [sigOf, parallelObs, List.map_map] at htail
      rw [htail]
      simp [monoProfile, List.replicate_succ]

/-- **Theorem 4 (`parallel_family_cover` — Linear `O(k)` Representative Cover)**:
Given `k` sorted thresholds `cs`, if `reps` contains a domain witness for every realizable
monotone profile `p ∈ monoProfiles cs.length`, then `reps` is a complete representative cover
for all `k` parallel hyperplane observations! -/
theorem parallel_family_cover {A : Type} (dom : A → Prop) (f : A → Int) (cs : List Int)
    (hS : Sorted cs) (reps : List A)
    (hInDom : ∀ r ∈ reps, dom r)
    (hCoverMono : ∀ p ∈ monoProfiles cs.length,
      (∃ x, dom x ∧ sigOf (parallelObs f cs) x = p) →
      ∃ r ∈ reps, sigOf (parallelObs f cs) r = p) :
    Covers dom (parallelObs f cs) reps := by
  refine ⟨hInDom, fun x hx => ?_⟩
  have hmem := parallel_sig_mem_monoProfiles f x cs hS
  obtain ⟨r, hr, heq⟩ := hCoverMono (sigOf (parallelObs f cs) x) hmem ⟨x, hx, rfl⟩
  exact ⟨r, hr, heq.symm⟩

-- Concrete check: 10 parallel hyperplanes have 11 monotone profiles instead of 2^10 = 1024!
example : (monoProfiles 10).length = 11 := by decide
example : monoProfile 4 2 = [false, false, true, true] := by decide

end SML.C.ObsPruning
