import Std.Tactic

namespace SML.MultiCounterAbstraction

/-- Values below the cutoff are retained and all other values share one key. -/
def cut (bound value : Nat) : Option (Fin bound) :=
  if h : value < bound then some ⟨value, h⟩ else none

def key {I Q : Type} (bound : I → Nat) (state : Q × (I → Nat)) :
    Q × ((i : I) → Option (Fin (bound i))) :=
  (state.1, fun i => cut (bound i) (state.2 i))

inductive Reach (initial : S → Prop) (step : S → S → Prop) : S → Prop
  | start : initial s → Reach initial step s
  | next : Reach initial step s → step s t → Reach initial step t

def image (project : S → A) (P : S → Prop) (a : A) : Prop :=
  ∃ s, P s ∧ project s = a

def edge (project : S → A) (step : S → S → Prop) (a b : A) : Prop :=
  ∃ s t, project s = a ∧ project t = b ∧ step s t

/-- Projection soundness. This applies to simultaneous updates and resets of any number
of counters, because each concrete edge supplies witnesses for its projection. -/
theorem reach_sound (project : S → A) (initial : S → Prop) (step : S → S → Prop)
    (h : Reach initial step s) :
    Reach (image project initial) (edge project step) (project s) := by
  induction h with
  | start hs => exact .start ⟨_, hs, rfl⟩
  | next _ hst ih => exact .next ih ⟨_, _, rfl, rfl, hst⟩

/-- OP-32(a) for componentwise cutoff keys on nonnegative counters. For
finite control and finitely many counters, the key space is finite. -/
theorem cutoff_sound {I Q : Type} (bound : I → Nat)
    (initial : (Q × (I → Nat)) → Prop)
    (step : (Q × (I → Nat)) → (Q × (I → Nat)) → Prop)
    {s : Q × (I → Nat)}
    (h : Reach initial step s) :
    Reach (image (key bound) initial) (edge (key bound) step) (key bound s) :=
  reach_sound (key bound) initial step h

/-- An exactness condition: whenever a reachable source key has an abstract
outgoing edge, at least one reachable concrete source can take that edge. -/
theorem reach_exact (project : S → A) (initial : S → Prop) (step : S → S → Prop)
    (lift : ∀ a b, image project (Reach initial step) a → edge project step a b →
      ∃ s t, Reach initial step s ∧ project s = a ∧ step s t ∧ project t = b) :
    Reach (image project initial) (edge project step) a ↔
      image project (Reach initial step) a := by
  constructor
  · intro h
    induction h with
    | start hs =>
      obtain ⟨s, hs, hp⟩ := hs
      exact ⟨s, .start hs, hp⟩
    | next _ hst ih =>
      obtain ⟨s, t, hs, _, hstep, ht⟩ := lift _ _ ih hst
      exact ⟨t, .next hs hstep, ht⟩
  · rintro ⟨s, hs, rfl⟩
    exact reach_sound project initial step hs

/-- Validate consecutive concrete states, returning the last state on success. -/
def replay (checkStep : S → S → Bool) (start : S) : List S → Option S
  | [] => some start
  | next :: rest => if checkStep start next then replay checkStep next rest else none

theorem replay_sound (checkStep : S → S → Bool) (initial : S → Prop) (step : S → S → Prop)
    (sound : ∀ s t, checkStep s t = true → step s t)
    (trace : List S) {start finish : S} (reachable : Reach initial step start)
    (checked : replay checkStep start trace = some finish) :
    Reach initial step finish := by
  induction trace generalizing start with
  | nil =>
    simp [replay] at checked
    exact checked ▸ reachable
  | cons next rest ih =>
    by_cases valid : checkStep start next = true
    · exact ih (.next reachable (sound start next valid)) (by simpa [replay, valid] using checked)
    · simp [replay, valid] at checked

structure Witness (A S : Type) where
  claimedKey : A
  initialState : S
  nextStates : List S

def checkWitness [DecidableEq A] (project : S → A)
    (checkInitial : S → Bool) (checkStep : S → S → Bool) (w : Witness A S) : Bool :=
  checkInitial w.initialState &&
    match replay checkStep w.initialState w.nextStates with
    | none => false
    | some finish => decide (project finish = w.claimedKey)

theorem witness_sound [DecidableEq A] (project : S → A)
    (checkInitial : S → Bool) (checkStep : S → S → Bool)
    (initial : S → Prop) (step : S → S → Prop)
    (initSound : ∀ s, checkInitial s = true → initial s)
    (stepSound : ∀ s t, checkStep s t = true → step s t)
    (w : Witness A S) (checked : checkWitness project checkInitial checkStep w = true) :
    image project (Reach initial step) w.claimedKey := by
  cases result : replay checkStep w.initialState w.nextStates with
  | none => simp [checkWitness, result] at checked
  | some finish =>
    simp only [checkWitness, result, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨finish, replay_sound checkStep initial step stepSound w.nextStates
      (.start (initSound _ checked.1)) result, checked.2⟩

/-- OP-32. Checking a concrete trace for each listed key only requires finite
replay. A sound enumeration of the initial keys and outgoing edges must also
show that the listed keys are closed. Together these checks prove exactness. -/
theorem audited_keys_exact [DecidableEq A] (project : S → A)
    (initial : S → Prop) (step : S → S → Prop)
    (checkInitial : S → Bool) (checkStep : S → S → Bool)
    (initSound : ∀ s, checkInitial s = true → initial s)
    (stepSound : ∀ s t, checkStep s t = true → step s t)
    (witnesses : List (Witness A S))
    (checked : witnesses.all (checkWitness project checkInitial checkStep) = true)
    (coversInitial : ∀ s, initial s → project s ∈ witnesses.map Witness.claimedKey)
    (closed : ∀ a b, a ∈ witnesses.map Witness.claimedKey → edge project step a b →
      b ∈ witnesses.map Witness.claimedKey)
    (a : A) :
    a ∈ witnesses.map Witness.claimedKey ↔ image project (Reach initial step) a := by
  constructor
  · intro member
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp member
    exact witness_sound project checkInitial checkStep initial step initSound stepSound w
      (List.all_eq_true.mp checked w hw)
  · rintro ⟨s, reachable, rfl⟩
    induction reachable with
    | start hs => exact coversInitial _ hs
    | next _ hst ih => exact closed _ _ ih ⟨_, _, rfl, rfl, hst⟩

def checkAudit [DecidableEq A] (project : S → A)
    (checkInitial : S → Bool) (checkStep : S → S → Bool)
    (initialKeys : List A) (successors : A → List A) (witnesses : List (Witness A S)) : Bool :=
  let keys := witnesses.map Witness.claimedKey
  witnesses.all (checkWitness project checkInitial checkStep) &&
    initialKeys.all (fun a => decide (a ∈ keys)) &&
    keys.all (fun a => (successors a).all (fun b => decide (b ∈ keys)))

/-- The finite audit also checks closure over the supplied successor lists.
Those lists may over-approximate the concrete graph. Their coverage and the
soundness of the concrete replay callbacks are the implementation obligations. -/
theorem checkAudit_exact [DecidableEq A] (project : S → A)
    (initial : S → Prop) (step : S → S → Prop)
    (checkInitial : S → Bool) (checkStep : S → S → Bool)
    (initSound : ∀ s, checkInitial s = true → initial s)
    (stepSound : ∀ s t, checkStep s t = true → step s t)
    (initialKeys : List A) (successors : A → List A)
    (initialCoverage : ∀ s, initial s → project s ∈ initialKeys)
    (edgeCoverage : ∀ a b, edge project step a b → b ∈ successors a)
    (witnesses : List (Witness A S))
    (checked : checkAudit project checkInitial checkStep initialKeys successors witnesses = true)
    (a : A) :
    a ∈ witnesses.map Witness.claimedKey ↔ image project (Reach initial step) a := by
  simp only [checkAudit, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  exact audited_keys_exact project initial step checkInitial checkStep initSound stepSound
    witnesses (List.all_eq_true.mpr checked.1.1)
    (fun s hs => checked.1.2 _ (initialCoverage s hs))
    (fun a b ha hb => checked.2 a ha b (edgeCoverage a b hb)) a

section Counterexample

/-
Both counters have B = 1. The only step subtracts one from each positive
counter and changes control to halted. The initial set contains all pairs
from 1 through 3 except (1,1). Thus the guards use only the constant 0.
-/
private abbrev Pair := Fin 4 × Fin 4

private abbrev initialPair (p : Pair) : Prop :=
  0 < p.1.val ∧ 0 < p.2.val ∧ (p.1.val ≠ 1 ∨ p.2.val ≠ 1)

/-- `∃` over `Fin n` is decidable (Lean 4.19 has the `∀` instance but not this one). -/
private instance finExists {n : Nat} (P : Fin n → Prop) [DecidablePred P] : Decidable (∃ a, P a) :=
  decidable_of_iff (¬ ∀ a, ¬ P a)
    ⟨fun h => Classical.byContradiction fun hn => h fun a ha => hn ⟨a, ha⟩, fun ⟨a, ha⟩ h => h a ha⟩

private instance pairExists (P : Pair → Prop) [DecidablePred P] :
    Decidable (∃ p, P p) :=
  decidable_of_iff (∃ a b, P (a, b)) ⟨
    fun ⟨a, b, h⟩ => ⟨(a, b), h⟩,
    fun ⟨(a, b), h⟩ => ⟨a, b, h⟩⟩

private instance pairForall (P : Pair → Prop) [DecidablePred P] :
    Decidable (∀ p, P p) :=
  decidable_of_iff (∀ a b, P (a, b)) ⟨fun h p => h p.1 p.2, fun h a b => h (a, b)⟩

private def down (p : Pair) : Pair :=
  (⟨p.1.val - 1, by have := p.1.isLt; omega⟩,
   ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)

private abbrev positive (p : Pair) : Prop := 0 < p.1.val ∧ 0 < p.2.val

private abbrev canReach (halted : Bool) (p : Pair) : Prop :=
  if halted then ∃ s, initialPair s ∧ positive s ∧ down s = p else initialPair p

private def pairKey (p : Pair) : Bool × Bool :=
  (decide (0 < p.1.val), decide (0 < p.2.val))

private def coordinate (p : Pair) (first : Bool) : Nat :=
  if first then p.1.val else p.2.val

private instance (halted : Bool) (p : Pair) : Decidable (canReach halted p) := by
  cases halted <;> unfold canReach <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    infer_instance

/-- Every key has the required marginal representatives for each saturated
coordinate. In the initial layer only the all-saturated key is reached.
In the halted layer the all-zero key needs no marginal representatives. -/
theorem marginal_representatives :
    ∀ (halted first : Bool) (a b : Bool),
      (halted = true ∨ (a = true ∧ b = true)) →
      (if first then a else b) = true →
      ∀ n : Fin 2, ∃ p : Pair,
        canReach halted p ∧ pairKey p = (a, b) ∧ coordinate p first = 1 + n.val := by
  intro halted first a b layer saturated
  cases halted <;> cases first <;> cases a <;> cases b <;>
    first | contradiction | decide

/-- The abstract decrement has an edge to the all-zero key, contributed by
the unreachable source (1,1) in the same initial key as the reachable (1,2). -/
theorem spurious_abstract_edge :
    (∃ s : Pair, initialPair s ∧ pairKey s = (true, true)) ∧
    (∃ s : Pair, positive s ∧ pairKey s = (true, true) ∧
      pairKey (down s) = (false, false)) ∧
    (∀ p : Pair, canReach true p → pairKey p ≠ (false, false)) := by
  decide

private def sampleInitial (s : Bool × Pair) : Prop :=
  s.1 = false ∧ initialPair s.2

private def sampleStep (s t : Bool × Pair) : Prop :=
  s.1 = false ∧ t.1 = true ∧ positive s.2 ∧ down s.2 = t.2

private def sampleKey (s : Bool × Pair) : Bool × (Bool × Bool) :=
  (s.1, pairKey s.2)

private theorem sample_reach_characterization (halted : Bool) (p : Pair) :
    Reach sampleInitial sampleStep (halted, p) ↔ canReach halted p := by
  constructor
  · intro h
    have characterize : ∀ s, Reach sampleInitial sampleStep s → canReach s.1 s.2 := by
      intro s hs
      induction hs with
      | @start s hi =>
        obtain ⟨halted, p⟩ := s
        obtain ⟨rfl, hp⟩ := hi
        exact hp
      | @next s t _ hstep ih =>
        obtain ⟨src, p⟩ := s
        obtain ⟨dst, q⟩ := t
        obtain ⟨rfl, rfl, hp, rfl⟩ := hstep
        exact ⟨p, ih, hp, rfl⟩
    exact characterize _ h
  · cases halted
    · intro h
      exact .start ⟨rfl, h⟩
    · rintro ⟨s, hi, hp, hs⟩
      exact .next (.start (s := (false, s)) ⟨rfl, hi⟩) ⟨rfl, rfl, hp, hs⟩

/-- The same counterexample stated in terms of the abstract and concrete
reachability relations used by the soundness theorem. -/
theorem projected_reach_not_complete :
    Reach (image sampleKey sampleInitial) (edge sampleKey sampleStep)
      (true, (false, false)) ∧
    ¬ image sampleKey (Reach sampleInitial sampleStep) (true, (false, false)) := by
  obtain ⟨⟨start, hStart, hStartKey⟩, ⟨source, hPositive, hSource, hTarget⟩, hMissing⟩ :=
    spurious_abstract_edge
  constructor
  · exact .next (s := (false, (true, true)))
      (.start ⟨(false, start), ⟨rfl, hStart⟩, congrArg (false, ·) hStartKey⟩)
      ⟨(false, source), (true, down source), congrArg (false, ·) hSource,
       congrArg (true, ·) hTarget, ⟨rfl, rfl, hPositive, rfl⟩⟩
  · rintro ⟨⟨halted, p⟩, hr, hk⟩
    have haltedEq : halted = true := congrArg Prod.fst hk
    subst halted
    exact hMissing p ((sample_reach_characterization true p).mp hr) (congrArg Prod.snd hk)

/-- Even when every reachable key satisfies the marginal check, an abstractly
reachable key can lack a reachable concrete state. -/
theorem marginal_check_not_sufficient :
    (∀ halted a b first,
      Reach (image sampleKey sampleInitial) (edge sampleKey sampleStep) (halted, (a, b)) →
      (if first then a else b) = true →
      ∀ n : Fin 2, ∃ p : Pair, Reach sampleInitial sampleStep (halted, p) ∧
        sampleKey (halted, p) = (halted, (a, b)) ∧ coordinate p first = 1 + n.val) ∧
    (∃ a, Reach (image sampleKey sampleInitial) (edge sampleKey sampleStep) a ∧
      ¬ image sampleKey (Reach sampleInitial sampleStep) a) := by
  constructor
  · intro halted a b first hr hs n
    have layer : halted = true ∨ (a = true ∧ b = true) := by
      cases hr with
      | start hi =>
        obtain ⟨state, ⟨_, hp⟩, hk⟩ := hi
        have keyEq : pairKey state.2 = (true, true) := by
          simp [pairKey, hp.1, hp.2.1]
        have ab : (true, true) = (a, b) := keyEq.symm.trans (congrArg Prod.snd hk)
        exact Or.inr ⟨(congrArg Prod.fst ab).symm, (congrArg Prod.snd ab).symm⟩
      | next _ he =>
        obtain ⟨_, dst, _, hk, _, hdst, _, _⟩ := he
        exact Or.inl ((congrArg Prod.fst hk).symm.trans hdst)
    obtain ⟨p, hp, hk, hn⟩ := marginal_representatives halted first a b layer hs n
    exact ⟨p, (sample_reach_characterization halted p).mpr hp, congrArg (halted, ·) hk, hn⟩
  · exact ⟨(true, (false, false)), projected_reach_not_complete⟩

end Counterexample
end SML.MultiCounterAbstraction
