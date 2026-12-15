/-
  OP-31: symmetry (for V54: identical parts in rings, a 2-block circulant group). The symmetries are maps of
  the configurations that keep the steps, the bad set and the start; each has an inverse among them. A canonical map picks for every
  configuration a representative of its orbit (can s = σ s for a symmetry σ). The search that keeps only representatives reaches a
  bad representative exactly when the model reaches a bad configuration: smaller by up to the size of the group, the same verdict.
-/

namespace SML.OrbitQuotient

variable {S : Type}

structure Symmetric (step : S → S → Prop) (bad : S → Prop) (s0 : S) (Sym : (S → S) → Prop) : Prop where
  step_sym : ∀ σ, Sym σ → ∀ s s', step s s' → step (σ s) (σ s')
  bad_sym : ∀ σ, Sym σ → ∀ s, bad (σ s) ↔ bad s
  init_sym : ∀ σ, Sym σ → σ s0 = s0
  inv : ∀ σ, Sym σ → ∃ τ, Sym τ ∧ ∀ s, τ (σ s) = s

inductive Reach (step : S → S → Prop) (s0 : S) : S → Prop
  | init : Reach step s0 s0
  | step {s s'} : Reach step s0 s → step s s' → Reach step s0 s'

/-- The search by representatives: from a representative, the steps, each target replaced by its representative. -/
inductive CanReach (step : S → S → Prop) (can : S → S) (s0 : S) : S → Prop
  | init : CanReach step can s0 (can s0)
  | step {t s'} : CanReach step can s0 t → step t s' → CanReach step can s0 (can s')

theorem reach_sym (step : S → S → Prop) (bad : S → Prop) (s0 : S) (Sym : (S → S) → Prop)
    (h : Symmetric step bad s0 Sym) (σ : S → S) (hσ : Sym σ) {s : S} (hr : Reach step s0 s) : Reach step s0 (σ s) := by
  induction hr with
  | init => rw [h.init_sym σ hσ]; exact Reach.init
  | step _ hs ih => exact Reach.step ih (h.step_sym σ hσ _ _ hs)

/-- Every representative the search reaches is reachable in the model. -/
theorem can_sound (step : S → S → Prop) (bad : S → Prop) (s0 : S) (Sym : (S → S) → Prop)
    (h : Symmetric step bad s0 Sym) (can : S → S) (hcan : ∀ s, ∃ σ, Sym σ ∧ can s = σ s)
    {t : S} (hr : CanReach step can s0 t) : Reach step s0 t := by
  induction hr with
  | init => obtain ⟨σ, hσ, e⟩ := hcan s0; rw [e]; exact reach_sym step bad s0 Sym h σ hσ Reach.init
  | step _ hs ih => obtain ⟨σ, hσ, e⟩ := hcan _; rw [e]; exact reach_sym step bad s0 Sym h σ hσ (Reach.step ih hs)

/-- Every reachable configuration has its representative reached by the search (the representative is one per orbit: the same for
    every member, can (σ s) = can s). -/
theorem can_complete (step : S → S → Prop) (bad : S → Prop) (s0 : S) (Sym : (S → S) → Prop)
    (h : Symmetric step bad s0 Sym) (can : S → S) (hcan : ∀ s, ∃ σ, Sym σ ∧ can s = σ s)
    (hone : ∀ σ, Sym σ → ∀ s, can (σ s) = can s) {s : S} (hr : Reach step s0 s) : CanReach step can s0 (can s) := by
  induction hr with
  | init => exact CanReach.init
  | @step s s' _ hs ih =>
    obtain ⟨σ, hσ, e⟩ := hcan s
    have h1 := h.step_sym σ hσ s s' hs
    rw [← e] at h1
    have h2 := CanReach.step ih h1
    rw [hone σ hσ s'] at h2
    exact h2

/-- The verdict: a bad configuration is reachable exactly when the search reaches a bad representative. -/
theorem verdict (step : S → S → Prop) (bad : S → Prop) (s0 : S) (Sym : (S → S) → Prop)
    (h : Symmetric step bad s0 Sym) (can : S → S) (hcan : ∀ s, ∃ σ, Sym σ ∧ can s = σ s)
    (hone : ∀ σ, Sym σ → ∀ s, can (σ s) = can s) :
    (∃ s, Reach step s0 s ∧ bad s) ↔ (∃ t, CanReach step can s0 t ∧ bad t) := by
  constructor
  · rintro ⟨s, hr, hb⟩
    obtain ⟨σ, hσ, e⟩ := hcan s
    exact ⟨can s, can_complete step bad s0 Sym h can hcan hone hr, by rw [e]; exact (h.bad_sym σ hσ s).mpr hb⟩
  · rintro ⟨t, hr, hb⟩
    exact ⟨t, can_sound step bad s0 Sym h can hcan hr, hb⟩

end SML.OrbitQuotient

namespace SML.OrbitQuotient

/-- The closure of the generator maps under composition, including the
empty word. The generator index can describe rotations of either block. -/
inductive Generated (gen : G → S → S) : (S → S) → Prop where
  | identity : Generated gen id
  | prepend (g : G) : Generated gen f → Generated gen (gen g ∘ f)

theorem Generated.compose {gen : G → S → S} (left : Generated gen f)
    (right : Generated gen h) : Generated gen (f ∘ h) := by
  induction left with
  | identity => exact right
  | prepend g _ ih => exact .prepend g ih

theorem Generated.inverse {gen : G → S → S}
    (undo : ∀ g, ∃ inv, Generated gen inv ∧ ∀ s, inv (gen g s) = s)
    (word : Generated gen f) : ∃ inv, Generated gen inv ∧ ∀ s, inv (f s) = s := by
  induction word with
  | identity => exact ⟨id, .identity, fun _ => rfl⟩
  | prepend g _ ih =>
    obtain ⟨back, backWord, cancels⟩ := ih
    obtain ⟨inverse, inverseWord, cancelGen⟩ := undo g
    exact ⟨back ∘ inverse, backWord.compose inverseWord,
      fun s => by simp [Function.comp_def, cancelGen, cancels]⟩

theorem generatorSymmetric {gen : G → S → S} {step : S → S → Prop}
    {bad : S → Prop} {start : S}
    (steps : ∀ g s t, step s t → step (gen g s) (gen g t))
    (observes : ∀ g s, bad (gen g s) ↔ bad s)
    (starts : ∀ g, gen g start = start)
    (undo : ∀ g, ∃ inv, Generated gen inv ∧ ∀ s, inv (gen g s) = s) :
    Symmetric step bad start (Generated gen) := by
  refine ⟨?_, ?_, ?_, fun _ word => word.inverse undo⟩
  · intro f word s t edge
    induction word with
    | identity => exact edge
    | prepend g _ ih => exact steps g _ _ ih
  · intro f word s
    induction word with
    | identity => exact Iff.rfl
    | prepend g _ ih => exact (observes g _).trans ih
  · intro f word
    induction word with
    | identity => rfl
    | prepend g _ ih => simpa [Function.comp_def, ih] using starts g

/-- A representative function only needs the invariance check on the
generators. Together with the generator checks for steps and observations,
this suffices for the full orbit verdict. -/
theorem verdictOfGenerators {gen : G → S → S} {step : S → S → Prop}
    {bad : S → Prop} {start : S} {can : S → S}
    (steps : ∀ g s t, step s t → step (gen g s) (gen g t))
    (observes : ∀ g s, bad (gen g s) ↔ bad s)
    (starts : ∀ g, gen g start = start)
    (undo : ∀ g, ∃ inv, Generated gen inv ∧ ∀ s, inv (gen g s) = s)
    (member : ∀ s, ∃ f, Generated gen f ∧ can s = f s)
    (invariant : ∀ g s, can (gen g s) = can s) :
    (∃ s, Reach step start s ∧ bad s) ↔ (∃ t, CanReach step can start t ∧ bad t) := by
  apply verdict step bad start (Generated gen)
    (generatorSymmetric steps observes starts undo) can member
  intro f word s
  induction word with
  | identity => rfl
  | prepend g _ ih => exact (invariant g _).trans ih

end SML.OrbitQuotient

namespace SML.OrbitQuotient

def repeatMap (f : S → S) : Nat → S → S
  | 0 => id
  | n + 1 => f ∘ repeatMap f n

theorem repeatedGenerator (gen : G → S → S) (g : G) (n : Nat) :
    Generated gen (repeatMap (gen g) n) := by
  induction n with
  | zero => exact .identity
  | succ _ ih => exact .prepend g ih

private theorem repeatMap_commutes (f : S → S) (n : Nat) (s : S) :
    repeatMap f n (f s) = f (repeatMap f n s) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

/-- For rotations, a positive return period supplies the inverse, so
the verifier does not need a separate inverse transition check. -/
theorem verdictOfRotations {gen : G → S → S} {step : S → S → Prop}
    {bad : S → Prop} {start : S} {can : S → S} (periodPred : G → Nat)
    (cycle : ∀ g s, repeatMap (gen g) (periodPred g + 1) s = s)
    (steps : ∀ g s t, step s t → step (gen g s) (gen g t))
    (observes : ∀ g s, bad (gen g s) ↔ bad s)
    (starts : ∀ g, gen g start = start)
    (member : ∀ s, ∃ f, Generated gen f ∧ can s = f s)
    (invariant : ∀ g s, can (gen g s) = can s) :
    (∃ s, Reach step start s ∧ bad s) ↔ (∃ t, CanReach step can start t ∧ bad t) := by
  apply verdictOfGenerators steps observes starts _ member invariant
  intro g
  refine ⟨repeatMap (gen g) (periodPred g), repeatedGenerator gen g _, fun s => ?_⟩
  exact (repeatMap_commutes (gen g) _ s).trans (cycle g s)

end SML.OrbitQuotient
namespace SML.TwoBlockCirculant

/-- Positions in each block of a directed, labelled two-block graph. -/
abbrev Position (n : Nat) := Fin (n + 1)
abbrev Vertex (n : Nat) := Bool × Position n
abbrev Edges (n : Nat) (Label : Type) := Label → Vertex n → Vertex n → Prop

def residue (n : Nat) (x : Int) : Position n :=
  ⟨(x % ((n : Int) + 1)).toNat, by
    have hnonneg := Int.emod_nonneg x (by omega : (n : Int) + 1 ≠ 0)
    have hlt := Int.emod_lt_of_pos x (by omega : 0 < (n : Int) + 1)
    omega⟩

theorem residue_val (n : Nat) (x : Int) :
    ((residue n x).val : Int) = x % ((n : Int) + 1) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

def shift (k : Int) (i : Position n) : Position n :=
  residue n ((i.val : Int) + k)

theorem shift_self (i : Position n) : shift 0 i = i := by
  apply Fin.ext
  have hi := i.isLt
  have h : ((shift 0 i).val : Int) = (i.val : Int) := by
    simp only [shift, residue_val, Int.add_zero]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

theorem shift_comp (k l : Int) (i : Position n) :
    shift l (shift k i) = shift (k + l) i := by
  apply Fin.ext
  have h : ((shift l (shift k i)).val : Int) = ((shift (k + l) i).val : Int) := by
    simp only [shift, residue_val]
    rw [Int.emod_add_emod, Int.add_assoc]
  omega

def offset (i j : Position n) : Position n := residue n ((j.val : Int) - i.val)

theorem offset_shift (k : Int) (i j : Position n) :
    offset (shift k i) (shift k j) = offset i j := by
  apply Fin.ext
  have h : ((offset (shift k i) (shift k j)).val : Int) = ((offset i j).val : Int) := by
    simp only [offset, shift, residue_val]
    rw [← Int.sub_emod]
    congr 1
    omega
  omega

theorem shift_to_origin (i : Position n) : shift (-(i.val : Int)) i = 0 := by
  apply Fin.ext
  simp [shift, residue, Int.add_right_neg]

theorem shift_to_offset (i j : Position n) : shift (-(i.val : Int)) j = offset i j := by
  simp only [shift, offset, Int.sub_eq_add_neg]

def rotate (k : Bool → Int) (u : Vertex n) : Vertex n := (u.1, shift (k u.1) u.2)

def Preserves (edges : Edges n L) (k : Bool → Int) : Prop :=
  ∀ label u v, edges label (rotate k u) (rotate k v) ↔ edges label u v

theorem rotate_inverse (k : Bool → Int) (u : Vertex n) :
    rotate (fun b => -k b) (rotate k u) = u := by
  obtain ⟨b, i⟩ := u
  simp only [rotate, shift_comp, Int.add_right_neg, shift_self]

/-- The entire labelled graph is determined by offsets from position zero
exactly when all simultaneous rotations preserve the labelled edges. -/
theorem simultaneous_iff (edges : Edges n L) :
    (∀ k : Int, Preserves edges (fun _ => k)) ↔
    (∀ label b c i j,
      edges label (b, i) (c, j) ↔ edges label (b, 0) (c, offset i j)) := by
  constructor
  · intro h label b c i j
    have preserved := h (-(i.val : Int)) label (b, i) (c, j)
    simpa only [rotate, shift_to_origin, shift_to_offset] using preserved.symm
  · intro normalized k label ⟨b, i⟩ ⟨c, j⟩
    simp only [rotate]
    rw [normalized label b c (shift k i) (shift k j), offset_shift, ← normalized]

/-- Independent rotations are available precisely when cross-block edges
of each label are either present at every pair of positions or absent
at every pair, and simultaneous rotations already preserve the graph. -/
theorem independent_iff (edges : Edges n L) :
    (∀ k, Preserves edges k) ↔
    ((∀ k : Int, Preserves edges (fun _ => k)) ∧
      ∀ label b c, b ≠ c → ∀ i j,
        edges label (b, i) (c, j) ↔ edges label (b, 0) (c, 0)) := by
  constructor
  · intro h
    refine ⟨fun k => h (fun _ => k), ?_⟩
    intro label b c hbc i j
    have preserved := h (fun block => if block = b then -(i.val : Int) else -(j.val : Int))
      label (b, i) (c, j)
    simpa [rotate, Ne.symm hbc, shift_to_origin] using preserved.symm
  · rintro ⟨diagonal, cross⟩ k label ⟨b, i⟩ ⟨c, j⟩
    by_cases hbc : b = c
    · subst c
      exact diagonal (k b) label (b, i) (b, j)
    · simp only [rotate]
      exact (cross label b c hbc _ _).trans (cross label b c hbc i j).symm

abbrev Configuration (n : Nat) (Value : Type) := Vertex n → Value

/-- Permute component values along with the vertices. -/
def rotateConfig (k : Bool → Int) (s : Configuration n V) : Configuration n V :=
  fun u => s (rotate (fun b => -k b) u)

theorem rotateConfig_at (k : Bool → Int) (s : Configuration n V) (u : Vertex n) :
    rotateConfig k s (rotate k u) = s u := by
  rw [rotateConfig, rotate_inverse]

theorem rotateConfig_inverse (k : Bool → Int) (s : Configuration n V) :
    rotateConfig (fun b => -k b) (rotateConfig k s) = s := by
  funext u
  simp only [rotateConfig, Int.neg_neg, rotate_inverse]

/-- A labelled edge selects a pair of components. Its rule depends only on
the label and the two local values. Every other component stays unchanged. -/
def PairStep (edges : Edges n L) (rule : L → V → V → V → V → Prop)
    (s t : Configuration n V) : Prop :=
  ∃ label u v, edges label u v ∧ rule label (s u) (s v) (t u) (t v) ∧
    ∀ w, w ≠ u → w ≠ v → t w = s w

theorem pairStep_rotated (edges : Edges n L) (rule : L → V → V → V → V → Prop)
    (k : Bool → Int) (preserves : Preserves edges k) {s t : Configuration n V}
    (step : PairStep edges rule s t) :
    PairStep edges rule (rotateConfig k s) (rotateConfig k t) := by
  obtain ⟨label, u, v, edge, update, frame⟩ := step
  refine ⟨label, rotate k u, rotate k v, (preserves label u v).mpr edge, ?_, ?_⟩
  · simpa only [rotateConfig_at] using update
  · intro w hwu hwv
    have inverse (x : Vertex n) : rotate k (rotate (fun b => -k b) x) = x := by
      simpa only [Int.neg_neg] using rotate_inverse (fun b => -k b) x
    apply frame
    · intro h
      exact hwu ((inverse w).symm.trans (congrArg (rotate k) h))
    · intro h
      exact hwv ((inverse w).symm.trans (congrArg (rotate k) h))

def simultaneousOrbit (σ : Configuration n V → Configuration n V) : Prop :=
  ∃ k : Int, σ = rotateConfig (fun _ => k)

theorem shift_mod (k : Int) (i : Position n) :
    shift (k % ((n : Int) + 1)) i = shift k i := by
  unfold shift residue
  congr 2
  rw [Int.add_comm (i.val : Int), Int.emod_add_emod, Int.add_comm k]

/-- Enumerating one rotation per position covers the orbit. The list may
contain duplicates when the configuration has a smaller period. -/
def rotations (s : Configuration n V) : List (Configuration n V) :=
  (List.range (n + 1)).map fun (k : Nat) => rotateConfig (fun _ => (k : Int)) s

theorem rotations_length (s : Configuration n V) : (rotations s).length = n + 1 := by
  simp [rotations]

theorem rotations_complete (s t : Configuration n V) :
    t ∈ rotations s ↔ ∃ k : Int, t = rotateConfig (fun _ => k) s := by
  constructor
  · intro h
    obtain ⟨k, _, eq⟩ := List.mem_map.mp h
    exact ⟨(k : Int), eq.symm⟩
  · rintro ⟨k, rfl⟩
    let r := residue n k
    apply List.mem_map.mpr
    refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
    funext u
    unfold rotateConfig
    apply congrArg s
    change (u.1, shift (-(r.val : Int)) u.2) = (u.1, shift (-k) u.2)
    apply congrArg (fun p => (u.1, p))
    have h : (-(r.val : Int)) % ((n : Int) + 1) = (-k) % ((n : Int) + 1) := by
      rw [residue_val]
      simp only [Int.neg_emod_eq_sub_emod]
      rw [Int.sub_emod _ (k % ((n : Int) + 1)), Int.emod_emod, ← Int.sub_emod]
    rw [← shift_mod (-(r.val : Int)), h, shift_mod]

theorem rotateConfig_zero (s : Configuration n V) : rotateConfig (fun _ => 0) s = s := by
  funext ⟨b, i⟩
  simp only [rotateConfig, rotate, Int.neg_zero, shift_self]

theorem rotateConfig_comp (k l : Int) (s : Configuration n V) :
    rotateConfig (fun _ => l) (rotateConfig (fun _ => k) s) =
      rotateConfig (fun _ => k + l) s := by
  funext ⟨b, i⟩
  simp only [rotateConfig, rotate, shift_comp]
  rw [show -l + -k = -(k + l) by omega]

theorem rotations_same (k : Int) (s t : Configuration n V) :
    t ∈ rotations (rotateConfig (fun _ => k) s) ↔ t ∈ rotations s := by
  simp only [rotations_complete]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨k + l, rotateConfig_comp k l s⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l - k, by rw [rotateConfig_comp, show k + (l - k) = l by omega]⟩

private def minimumByRank (rank : A → Nat) (fallback : A) (xs : List A) : A :=
  xs.foldr (fun x best => if rank x ≤ rank best then x else best) fallback

private theorem minimumByRank_spec (rank : A → Nat) (fallback : A) (xs : List A) :
    minimumByRank rank fallback xs ∈ fallback :: xs ∧
      ∀ x ∈ fallback :: xs, rank (minimumByRank rank fallback xs) ≤ rank x := by
  induction xs with
  | nil => simp [minimumByRank]
  | cons head tail ih =>
    rw [show minimumByRank rank fallback (head :: tail) =
      (if rank head ≤ rank (minimumByRank rank fallback tail)
       then head else minimumByRank rank fallback tail) from rfl]
    have keep {x : A} (hx : x ∈ fallback :: tail) : x ∈ fallback :: head :: tail := by
      simp only [List.mem_cons] at *
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases cmp : rank head ≤ rank (minimumByRank rank fallback tail)
    · refine ⟨by simp [cmp], ?_⟩
      intro x hx
      simp only [if_pos cmp]
      simp only [List.mem_cons] at hx
      rcases hx with eq | eq | hx
      · rw [eq]
        exact Nat.le_trans cmp (ih.2 fallback (by simp))
      · rw [eq]
        exact Nat.le_refl _
      · exact Nat.le_trans cmp (ih.2 x (List.mem_cons_of_mem _ hx))
    · refine ⟨by simpa only [if_neg cmp] using keep ih.1, ?_⟩
      intro x hx
      simp only [if_neg cmp]
      simp only [List.mem_cons] at hx
      rcases hx with eq | eq | hx
      · rw [eq]
        exact ih.2 fallback (by simp)
      · rw [eq]
        omega
      · exact ih.2 x (List.mem_cons_of_mem _ hx)

/-- Choose the least-ranked rotation. The rank must be injective for
the choice to be unambiguous across different listings of an orbit. -/
def representative (rank : Configuration n V → Nat) (s : Configuration n V) :
    Configuration n V := minimumByRank rank s (rotations s)

theorem representative_spec (rank : Configuration n V → Nat) (s : Configuration n V) :
    representative rank s ∈ rotations s ∧
      ∀ t ∈ rotations s, rank (representative rank s) ≤ rank t := by
  have m := minimumByRank_spec rank s (rotations s)
  have hs : s ∈ rotations s := (rotations_complete _ _).mpr ⟨0, (rotateConfig_zero s).symm⟩
  constructor
  · rcases List.mem_cons.mp m.1 with eq | member
    · change minimumByRank rank s (rotations s) ∈ rotations s
      rw [eq]
      exact hs
    · exact member
  · intro t ht
    exact m.2 t (List.mem_cons_of_mem _ ht)

theorem representative_constant (rank : Configuration n V → Nat)
    (injective : ∀ {s t}, rank s = rank t → s = t) (k : Int) (s : Configuration n V) :
    representative rank (rotateConfig (fun _ => k) s) = representative rank s := by
  apply injective
  apply Nat.le_antisymm
  · apply (representative_spec rank _).2
    exact (rotations_same k s _).mpr (representative_spec rank s).1
  · apply (representative_spec rank s).2
    exact (rotations_same k s _).mp (representative_spec rank _).1

/-- OP-31 for labelled pair updates with block-constant initial data.
An orbit representative preserves the existence of a reachable bad state
when the bad predicate is invariant under the simultaneous rotations. -/
theorem pairStep_orbit_verdict (edges : Edges n L) (rule : L → V → V → V → V → Prop)
    (offsetEdges : ∀ label b c i j,
      edges label (b, i) (c, j) ↔ edges label (b, 0) (c, offset i j))
    (initialValue : Bool → V) (bad : Configuration n V → Prop)
    (badStable : ∀ k : Int, ∀ s, bad (rotateConfig (fun _ => k) s) ↔ bad s)
    (rank : Configuration n V → Nat)
    (injective : ∀ {s t}, rank s = rank t → s = t) :
    (∃ s, OrbitQuotient.Reach (PairStep edges rule) (fun u => initialValue u.1) s ∧ bad s) ↔
    (∃ s, OrbitQuotient.CanReach (PairStep edges rule) (representative rank) (fun u => initialValue u.1) s ∧ bad s) := by
  refine OrbitQuotient.verdict _ _ _ simultaneousOrbit ?_ (representative rank) ?_ ?_
  · constructor
    · rintro σ ⟨k, rfl⟩ s t hs
      exact pairStep_rotated edges rule _ ((simultaneous_iff edges).mpr offsetEdges k) hs
    · rintro σ ⟨k, rfl⟩ s
      exact badStable k s
    · rintro σ ⟨_, rfl⟩
      rfl
    · rintro σ ⟨k, rfl⟩
      exact ⟨rotateConfig (fun _ => -k), ⟨-k, rfl⟩, rotateConfig_inverse (fun _ => k)⟩
  · intro s
    obtain ⟨k, hk⟩ := (rotations_complete _ _).mp (representative_spec rank s).1
    exact ⟨rotateConfig (fun _ => k), ⟨k, rfl⟩, hk⟩
  · rintro σ ⟨k, rfl⟩ s
    exact representative_constant rank injective k s

/-- Matching each position to the same position in the other block
is compatible with simultaneous rotation, while shifting only one
block breaks a cross-block edge. -/
theorem matched_blocks_counterexample :
    let edges : Edges 1 Unit := fun _ u v => u.1 ≠ v.1 ∧ u.2 = v.2
    (∀ k : Int, Preserves edges (fun _ => k)) ∧
      ¬ Preserves edges (fun b => if b then 1 else 0) := by
  dsimp
  constructor
  · intro k label u v
    constructor
    · rintro ⟨hb, hi⟩
      have inverse := congrArg (shift (-k)) hi
      simp only [rotate, shift_comp, Int.add_right_neg, shift_self] at inverse
      exact ⟨hb, inverse⟩
    · rintro ⟨hb, hi⟩
      exact ⟨hb, congrArg (shift k) hi⟩
  · intro h
    have edge := (h () (false, 0) (true, 0)).mpr ⟨by decide, rfl⟩
    have different : ¬ (rotate (fun b => if b then 1 else 0) (false, (0 : Position 1))).2 =
        (rotate (fun b => if b then 1 else 0) (true, (0 : Position 1))).2 := by decide
    exact different edge.2

end SML.TwoBlockCirculant
