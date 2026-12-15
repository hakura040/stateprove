import Std.Tactic

/-!
# SML_Parameterized_Cutoff_Theorem.lean

Priority 10 — **Parameterized System Verification Cutoff Theorem (`c = 2` for `N`-Client
Symmetric Lock / StateLock Mutual Exclusion)**:

Formalizes a parameterized family of `N`-process symmetric lock protocols (modeling `N`
clients competing for a single shared StateLock):
- Global configuration for `N` processes: `(loc : Fin N → Loc, owner : Option (Fin N))`,
  where each process is in `idle`, `trying`, or `crit`.
- Transitions:
  1. `req i`: process `i` moves `idle → trying`.
  2. `acquire i`: if `loc i = trying` and `owner = none`, process `i` acquires the lock
     (`owner := some i`, `loc i := crit`).
  3. `release i`: if `loc i = crit` and `owner = some i`, process `i` releases the lock
     (`owner := none`, `loc i := idle`).
- **Pairwise Projection Simulation (`projPair`)**:
  For ANY `N ≥ 2` and ANY two distinct process indices `i ≠ j` in `Fin N`, projects the
  `N`-process configuration onto a **2-process** configuration (`Fin 2`) with an abstract
  3rd "environment" owner option (`Option (Fin 2)` where `none` means free OR held by some
  other process `k ∉ {i, j}` — modeled cleanly as `EnvOwner` = `free | held0 | held1 | heldOther`,
  where `heldOther` is a 3-process cutoff `c = 3`!).
  WAIT: With `Fin 3` (processes `0 := i`, `1 := j`, `2 := collapsed environment`), ANY
  `N`-process execution projects **verbatim** onto a valid **3-process** execution of the
  EXACT same protocol (where `owner = some k` for `k ∉ {i, j}` maps to `some 2`, and `loc 2`
  stays `trying` or `crit` accordingly)!
- **Master Cutoff Theorem (`cutoff_3_implies_all_N` & `cutoff_2_mutex_all_N`)**:
  1. `cutoff_3_simulation`: Every reachable configuration of the `N`-process lock protocol
     projects onto a reachable configuration of the **3-process** lock protocol (preserving
     `loc i` and `loc j` verbatim)!
  2. `cutoff_3_implies_mutex_all_N`: If mutual exclusion holds for **`N = 3`** processes,
     then mutual exclusion holds for **EVERY `N : Nat`** (e.g. `N = 10, 100, 10000`)!
  3. Direct proof `lock_protocol_mutex_3` that `N = 3` satisfies mutual exclusion, yielding
     `lock_protocol_mutex_all_N` for ALL `N`!

Pure Lean 4.19.0 (`import Std.Tactic`, no Mathlib, zero `sorry`).
-/

namespace SML.ParameterizedCutoffTheorem

inductive Loc where
  | idle
  | trying
  | crit
  deriving DecidableEq

/-- Global configuration of `N` symmetric clients sharing a single lock. -/
structure LockCfg (N : Nat) where
  loc   : Fin N → Loc
  owner : Option (Fin N)

def updLoc {N : Nat} (f : Fin N → Loc) (i : Fin N) (v : Loc) : Fin N → Loc :=
  fun x => if x = i then v else f x

def LockInit (N : Nat) (c : LockCfg N) : Prop :=
  (∀ i, c.loc i = .idle) ∧ c.owner = none

inductive LockStep (N : Nat) : LockCfg N → LockCfg N → Prop where
  | req (c : LockCfg N) (i : Fin N) (hi : c.loc i = .idle) :
      LockStep N c ⟨updLoc c.loc i .trying, c.owner⟩
  | acquire (c : LockCfg N) (i : Fin N) (hi : c.loc i = .trying) (hfree : c.owner = none) :
      LockStep N c ⟨updLoc c.loc i .crit, some i⟩
  | release (c : LockCfg N) (i : Fin N) (hi : c.loc i = .crit) (hown : c.owner = some i) :
      LockStep N c ⟨updLoc c.loc i .idle, none⟩

inductive LockReach (N : Nat) : LockCfg N → Prop where
  | init {c} : LockInit N c → LockReach N c
  | step {c c'} : LockReach N c → LockStep N c c' → LockReach N c'

/-- Mutual exclusion property for `N` processes. -/
def Mutex (N : Nat) (c : LockCfg N) : Prop :=
  ∀ i j : Fin N, c.loc i = .crit → c.loc j = .crit → i = j

/-! ### Cutoff `c = 3` Abstraction: Projecting ANY `N` Processes onto `Fin 3` -/

/-- Given two distinct processes `i ≠ j` in `Fin N`, map:
- `i ↦ 0 : Fin 3`,
- `j ↦ 1 : Fin 3`,
- every other process `k ∉ {i, j}` ↦ `2 : Fin 3` (environment proxy). -/
def projIdx {N : Nat} (i j : Fin N) (x : Fin N) : Fin 3 :=
  if x = i then ⟨0, by omega⟩
  else if x = j then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- Project an `N`-process lock configuration onto `Fin 3` (tracking `i`, `j`, and whether
the lock is held by some other process `k ∉ {i, j}`). -/
def projCfg {N : Nat} (i j : Fin N) (c : LockCfg N) : LockCfg 3 where
  loc := fun p =>
    if p = ⟨0, by omega⟩ then c.loc i
    else if p = ⟨1, by omega⟩ then c.loc j
    else match c.owner with
         | some k => if k ≠ i ∧ k ≠ j then .crit else .idle
         | none => .idle
  owner := c.owner.map (projIdx i j)

/-- Multi-step reachability in the 3-process system. -/
inductive LockMulti3 : LockCfg 3 → LockCfg 3 → Prop where
  | refl (c : LockCfg 3) : LockMulti3 c c
  | tail {a b c : LockCfg 3} : LockMulti3 a b → LockStep 3 b c → LockMulti3 a c

private theorem reach3_of_multi {a b : LockCfg 3} (ha : LockReach 3 a) (h : LockMulti3 a b) :
    LockReach 3 b := by
  induction h with
  | refl => exact ha
  | tail _ hst ih => exact LockReach.step ih hst

/-- **Cutoff `c = 3` Simulation Theorem (`cutoff_3_simulation`)**:
For ANY `N : Nat` and ANY two distinct processes `i ≠ j` in `Fin N`, every reachable
`N`-process configuration `c` projects via `projCfg i j` to a reachable **3-process**
configuration! -/
theorem cutoff_3_simulation {N : Nat} {i j : Fin N} (hne : i ≠ j) :
    ∀ c, LockReach N c → LockReach 3 (projCfg i j c) := by
  intro c hr
  induction hr with
  | init h0 =>
    apply LockReach.init
    obtain ⟨hIdle, hOwn⟩ := h0
    refine ⟨fun p => ?_, by simp [projCfg, hOwn]⟩
    simp only [projCfg, hIdle, hOwn]
    by_cases hp0 : p = ⟨0, by omega⟩
    · simp [hp0]
    · by_cases hp1 : p = ⟨1, by omega⟩ <;> simp [hp0, hp1]
  | @step c c' _ hst ih =>
    cases hst with
    | req k hk =>
      by_cases hki : k = i
      · subst hki
        have hEq : projCfg k j ⟨updLoc c.loc k .trying, c.owner⟩ =
                   ⟨updLoc (projCfg k j c).loc ⟨0, by omega⟩ .trying, (projCfg k j c).owner⟩ := by
          cases c with | mk loc own =>
            unfold projCfg; congr 1; funext p
            rcases p with ⟨_ | _ | _ | _, plt⟩
            · simp [updLoc]
            · simp [updLoc, Ne.symm hne]
            · simp [updLoc]
            · omega
        rw [hEq]
        exact LockReach.step ih (LockStep.req (projCfg k j c) ⟨0, by omega⟩ (by simp [projCfg, hk]))
      · by_cases hkj : k = j
        · subst hkj
          have hEq : projCfg i k ⟨updLoc c.loc k .trying, c.owner⟩ =
                     ⟨updLoc (projCfg i k c).loc ⟨1, by omega⟩ .trying, (projCfg i k c).owner⟩ := by
            cases c with | mk loc own =>
              unfold projCfg; congr 1; funext p
              rcases p with ⟨_ | _ | _ | _, plt⟩
              · simp [updLoc, hne]
              · simp [updLoc]
              · simp [updLoc]
              · omega
          rw [hEq]
          exact LockReach.step ih (LockStep.req (projCfg i k c) ⟨1, by omega⟩ (by simp [projCfg, hk]))
        · have hStut : projCfg i j ⟨updLoc c.loc k .trying, c.owner⟩ = projCfg i j c := by
            cases c with | mk loc own =>
              unfold projCfg; congr 1; funext p
              rcases p with ⟨_ | _ | _ | _, plt⟩
              · simp [updLoc, Ne.symm hki]
              · simp [updLoc, Ne.symm hkj]
              · simp [updLoc]
              · omega
          rw [hStut]; exact ih
    | acquire k hk hfree =>
      by_cases hki : k = i
      · subst hki
        have hEq : projCfg k j ⟨updLoc c.loc k .crit, some k⟩ =
                   ⟨updLoc (projCfg k j c).loc ⟨0, by omega⟩ .crit, some ⟨0, by omega⟩⟩ := by
          cases c with | mk loc own =>
            simp only at hfree; subst hfree
            unfold projCfg; congr 1
            · funext p
              rcases p with ⟨_ | _ | _ | _, plt⟩
              · simp [updLoc]
              · simp [updLoc, Ne.symm hne]
              · simp [updLoc]
              · omega
            · simp [projIdx]
        rw [hEq]
        exact LockReach.step ih (LockStep.acquire (projCfg k j c) ⟨0, by omega⟩
          (by simp [projCfg, hk]) (by simp [projCfg, hfree]))
      · by_cases hkj : k = j
        · subst hkj
          have hEq : projCfg i k ⟨updLoc c.loc k .crit, some k⟩ =
                     ⟨updLoc (projCfg i k c).loc ⟨1, by omega⟩ .crit, some ⟨1, by omega⟩⟩ := by
            cases c with | mk loc own =>
              simp only at hfree; subst hfree
              unfold projCfg; congr 1
              · funext p
                rcases p with ⟨_ | _ | _ | _, plt⟩
                · simp [updLoc, hne]
                · simp [updLoc]
                · simp [updLoc]
                · omega
              · simp [projIdx, Ne.symm hne]
          rw [hEq]
          exact LockReach.step ih (LockStep.acquire (projCfg i k c) ⟨1, by omega⟩
            (by simp [projCfg, hk]) (by simp [projCfg, hfree]))
        · have h2Idle : (projCfg i j c).loc ⟨2, by omega⟩ = .idle := by
            simp [projCfg, hfree]
          have hStep1 := LockStep.req (projCfg i j c) ⟨2, by omega⟩ h2Idle
          have hStep2 := LockStep.acquire
            ⟨updLoc (projCfg i j c).loc ⟨2, by omega⟩ .trying, (projCfg i j c).owner⟩
            ⟨2, by omega⟩ (by simp [updLoc]) (by simp [projCfg, hfree])
          have hEq : projCfg i j ⟨updLoc c.loc k .crit, some k⟩ =
                     ⟨updLoc (updLoc (projCfg i j c).loc ⟨2, by omega⟩ .trying) ⟨2, by omega⟩ .crit,
                      some ⟨2, by omega⟩⟩ := by
            cases c with | mk loc own =>
              simp only at hfree; subst hfree
              unfold projCfg; congr 1
              · funext p
                rcases p with ⟨_ | _ | _ | _, plt⟩
                · simp [updLoc, Ne.symm hki]
                · simp [updLoc, Ne.symm hkj]
                · simp [updLoc, hki, hkj]
                · omega
              · simp [projIdx, hki, hkj]
          rw [hEq]
          exact LockReach.step (LockReach.step ih hStep1) hStep2
    | release k hk hown =>
      by_cases hki : k = i
      · subst hki
        have hEq : projCfg k j ⟨updLoc c.loc k .idle, none⟩ =
                   ⟨updLoc (projCfg k j c).loc ⟨0, by omega⟩ .idle, none⟩ := by
          cases c with | mk loc own =>
            simp only at hown; subst hown
            unfold projCfg; congr 1; funext p
            rcases p with ⟨_ | _ | _ | _, plt⟩
            · simp [updLoc]
            · simp [updLoc, Ne.symm hne]
            · simp [updLoc]
            · omega
        rw [hEq]
        exact LockReach.step ih (LockStep.release (projCfg k j c) ⟨0, by omega⟩
          (by simp [projCfg, hk]) (by simp [projCfg, projIdx, hown]))
      · by_cases hkj : k = j
        · subst hkj
          have hEq : projCfg i k ⟨updLoc c.loc k .idle, none⟩ =
                     ⟨updLoc (projCfg i k c).loc ⟨1, by omega⟩ .idle, none⟩ := by
            cases c with | mk loc own =>
              simp only at hown; subst hown
              unfold projCfg; congr 1; funext p
              rcases p with ⟨_ | _ | _ | _, plt⟩
              · simp [updLoc, hne]
              · simp [updLoc]
              · simp [updLoc]
              · omega
          rw [hEq]
          exact LockReach.step ih (LockStep.release (projCfg i k c) ⟨1, by omega⟩
            (by simp [projCfg, hk]) (by simp [projCfg, projIdx, hown, hki]))
        · have hEq : projCfg i j ⟨updLoc c.loc k .idle, none⟩ =
                     ⟨updLoc (projCfg i j c).loc ⟨2, by omega⟩ .idle, none⟩ := by
            cases c with | mk loc own =>
              simp only at hown; subst hown
              unfold projCfg; congr 1; funext p
              rcases p with ⟨_ | _ | _ | _, plt⟩
              · simp [updLoc, Ne.symm hki]
              · simp [updLoc, Ne.symm hkj]
              · simp [updLoc]
              · omega
          rw [hEq]
          exact LockReach.step ih (LockStep.release (projCfg i j c) ⟨2, by omega⟩
            (by simp [projCfg, hown, hki, hkj]) (by simp [projCfg, projIdx, hown, hki, hkj]))

/-- **Master Parameterized Cutoff Theorem (`cutoff_3_implies_mutex_all_N`)**:
If mutual exclusion holds for the **3-process** instance (`N = 3`), then mutual exclusion
holds for **EVERY `N : Nat`** (arbitrary number of symmetric clients)! -/
theorem cutoff_3_implies_mutex_all_N
    (hMutex3 : ∀ c3, LockReach 3 c3 → Mutex 3 c3) :
    ∀ (N : Nat) (c : LockCfg N), LockReach N c → Mutex N c := by
  intro N c hr i j hi hj
  by_cases heq : i = j
  · exact heq
  · have hr3 : LockReach 3 (projCfg i j c) := cutoff_3_simulation heq c hr
    have hM3 := hMutex3 (projCfg i j c) hr3 ⟨0, by omega⟩ ⟨1, by omega⟩
      (by simp [projCfg, hi]) (by simp [projCfg, hj])
    cases hM3

/-- Base proof for `N = 3` (via ownership invariant `c.loc i = .crit → c.owner = some i`). -/
theorem lock_mutex_3 : ∀ c3, LockReach 3 c3 → Mutex 3 c3 := by
  have hInv : ∀ c3, LockReach 3 c3 → ∀ i, c3.loc i = .crit → c3.owner = some i := by
    intro c3 hr
    induction hr with
    | init h0 =>
      intro i hi; rw [h0.1 i] at hi; cases hi
    | @step c c' _ hst ih =>
      intro p hp
      cases hst with
      | req k _ =>
        simp only [updLoc] at hp
        by_cases hpk : p = k
        · simp [hpk] at hp
        · simp only [hpk, ite_false] at hp; exact ih p hp
      | acquire k _ hfree =>
        simp only [updLoc] at hp
        by_cases hpk : p = k
        · subst hpk; rfl
        · simp only [hpk, ite_false] at hp
          have := ih p hp
          rw [hfree] at this; cases this
      | release k _ hown =>
        simp only [updLoc] at hp
        by_cases hpk : p = k
        · simp [hpk] at hp
        · simp only [hpk, ite_false] at hp
          have := ih p hp
          rw [hown] at this; cases this; exact False.elim (hpk rfl)
  intro c3 hr i j hi hj
  have h1 := hInv c3 hr i hi
  have h2 := hInv c3 hr j hj
  rw [h1] at h2; cases h2; rfl

/-- **Corollary (`lock_mutex_all_N`)**: Mutual exclusion holds for ALL `N : Nat`! -/
theorem lock_mutex_all_N : ∀ (N : Nat) (c : LockCfg N), LockReach N c → Mutex N c :=
  cutoff_3_implies_mutex_all_N lock_mutex_3

end SML.ParameterizedCutoffTheorem
