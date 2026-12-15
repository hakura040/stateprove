import Std.Tactic

namespace SML.TransitionFragments

def iterate {State : Type} (step : State → State) : Nat → State → State
  | 0, state => state
  | k + 1, state => iterate step k (step state)

theorem affineValue (x d : Int) (k : Nat) :
    iterate (· + d) k x = x + (k : Int) * d := by
  induction k generalizing x with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate, ih]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- For positive drift, the quotient is the only candidate zero time. -/
theorem affineZero (x d : Int) (k : Nat) (hd : 0 < d) :
    iterate (· + d) k x = 0 ↔
      x ≤ 0 ∧ (-x) % d = 0 ∧ (k : Int) = (-x) / d := by
  rw [affineValue]
  constructor
  · intro hz
    have hp : d * (k : Int) = -x := by
      rw [Int.mul_comm]
      omega
    have hn := Int.mul_nonneg (Int.le_of_lt hd) (by omega : 0 ≤ (k : Int))
    have hdiv : d ∣ -x := ⟨(k : Int), hp.symm⟩
    refine ⟨by omega, Int.emod_eq_zero_of_dvd hdiv, ?_⟩
    rw [← hp, Int.mul_ediv_cancel_left _ (by omega : d ≠ 0)]
  · rintro ⟨_, hr, hk⟩
    have h := Int.ediv_add_emod (-x) d
    rw [hr, ← hk, Int.mul_comm d] at h
    omega

theorem affineZeroExists (x d : Int) (hd : 0 < d) :
    (∃ k : Nat, iterate (· + d) k x = 0) ↔ x ≤ 0 ∧ (-x) % d = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hx, hr, _⟩ := (affineZero x d k hd).mp hk
    exact ⟨hx, hr⟩
  · rintro ⟨hx, hr⟩
    have hq := Int.ediv_nonneg (a := -x) (b := d) (by omega) (by omega)
    refine ⟨((-x) / d).toNat, (affineZero _ _ _ hd).mpr ⟨hx, hr, ?_⟩⟩
    exact Int.toNat_of_nonneg hq

/-- A coordinate after j complete repetitions and one fixed cycle prefix. -/
def cycleValue {Coord : Type} (start drift prefixOffset : Coord → Int) (j : Nat)
    (i : Coord) : Int :=
  start i + (j : Int) * drift i + prefixOffset i

theorem cyclePrefixNonnegative {Coord : Type} (start drift prefixOffset : Coord → Int)
    (last : Nat) :
    (∀ j : Nat, j ≤ last → ∀ i, 0 ≤ cycleValue start drift prefixOffset j i) ↔
    ((∀ i, 0 ≤ cycleValue start drift prefixOffset 0 i) ∧
     (∀ i, 0 ≤ cycleValue start drift prefixOffset last i)) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_le _), h last (Nat.le_refl _)⟩
  · rintro ⟨hfirst, hlast⟩ j hj i
    have hf := hfirst i
    have hl := hlast i
    unfold cycleValue at *
    by_cases hsign : 0 ≤ drift i
    · have hproduct := Int.mul_nonneg (by omega : 0 ≤ (j : Int)) hsign
      simp at hf
      omega
    · have hj' : (j : Int) ≤ (last : Int) := by omega
      have hproduct := Int.mul_le_mul_of_nonpos_right hj' (by omega : drift i ≤ 0)
      omega

/-- Check every before-edge prefixOffset of the first and last copies,
and the endpoint after the block of count + 1 copies. -/
theorem cycleBlockLegal {Coord Prefix : Type}
    (start drift : Coord → Int) (offset : Prefix → Coord → Int)
    (empty : Prefix) (hempty : ∀ i, offset empty i = 0)
    (count : Nat) :
    ((∀ j : Nat, j < count + 1 → ∀ p i, 0 ≤ cycleValue start drift (offset p) j i) ∧
      (∀ i, 0 ≤ cycleValue start drift (offset empty) (count + 1) i)) ↔
    ((∀ p i, 0 ≤ cycleValue start drift (offset p) 0 i) ∧
     (∀ p i, 0 ≤ cycleValue start drift (offset p) count i) ∧
     (∀ i, 0 ≤ start i + ((count + 1 : Nat) : Int) * drift i)) := by
  constructor
  · rintro ⟨hprefix, hfinal⟩
    refine ⟨hprefix 0 (by omega), hprefix count (by omega), ?_⟩
    intro i
    simpa [cycleValue, hempty i] using hfinal i
  · rintro ⟨hfirst, hlast, hfinal⟩
    constructor
    · intro j hj p
      exact (cyclePrefixNonnegative start drift (offset p) count).mpr
        ⟨hfirst p, hlast p⟩ j (by omega)
    · intro i
      simpa [cycleValue, hempty i] using hfinal i

theorem rankAfter {State : Type} (recover : State → State)
    (rank : State → Nat)
    (hzero : ∀ s, rank s = 0 → rank (recover s) = 0)
    (hdrop : ∀ s, 0 < rank s → rank (recover s) < rank s)
    (k : Nat) (s : State) :
    rank (iterate recover k s) ≤ rank s - k := by
  induction k generalizing s with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate]
    have h := ih (recover s)
    by_cases hz : rank s = 0
    · have hnext := hzero s hz
      omega
    · have hnext := hdrop s (by omega)
      omega

/-- A designated command with a bounded decreasing rank gives a reset word. -/
theorem resetByRank {State : Type} (recover : State → State)
    (target : State) (rank : State → Nat) (n : Nat)
    (hzero : ∀ s, rank s = 0 ↔ s = target)
    (hfixed : recover target = target)
    (hdrop : ∀ s, 0 < rank s → rank (recover s) < rank s)
    (hbound : ∀ s, rank s ≤ n - 1) :
    ∀ s, iterate recover (n - 1) s = target := by
  intro s
  apply (hzero _).mp
  have hstay : ∀ s, rank s = 0 → rank (recover s) = 0 := by
    intro t ht
    rw [(hzero t).mp ht, hfixed]
    exact (hzero target).mpr rfl
  have h := rankAfter recover rank hstay hdrop (n - 1) s
  have hb := hbound s
  omega

end SML.TransitionFragments
