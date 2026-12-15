import Std.Tactic

namespace SML.RupSoundness

structure Literal (Var : Type) where
  var : Var
  positive : Bool
  deriving DecidableEq

def complement (lit : Literal Var) : Literal Var :=
  ⟨lit.var, !lit.positive⟩

def holds (value : Var → Bool) (lit : Literal Var) : Prop :=
  value lit.var = lit.positive

theorem complementIff (value : Var → Bool) (lit : Literal Var) :
    holds value (complement lit) ↔ ¬ holds value lit := by
  obtain ⟨v, plus⟩ := lit
  cases plus <;> cases eq : value v <;> simp [holds, complement, eq]

abbrev Clause (Var : Type) := List (Literal Var)
abbrev Formula (Var : Type) := List (Clause Var)

def modelsClause (value : Var → Bool) (clause : Clause Var) : Prop :=
  ∃ lit ∈ clause, holds value lit

def modelsFormula (value : Var → Bool) (formula : Formula Var) : Prop :=
  ∀ clause ∈ formula, modelsClause value clause

def modelsAssignments (value : Var → Bool) (trail : Clause Var) : Prop :=
  ∀ lit ∈ trail, holds value lit

/-- Clause patterns emitted by andLit, orLit and lit in smt.cjs. The
output literal stands for the fresh positive gate variable. -/
def andClauses (out : Literal Var) (args : Clause Var) : Formula Var :=
  (out :: args.map complement) :: args.map (fun arg => [complement out, arg])

def orClauses (out : Literal Var) (args : Clause Var) : Formula Var :=
  (complement out :: args) :: args.map (fun arg => [out, complement arg])

def iffClauses (out a b : Literal Var) : Formula Var :=
  [[complement out, complement a, b], [complement out, a, complement b],
   [out, a, b], [out, complement a, complement b]]

def iteClauses (out condition a b : Literal Var) : Formula Var :=
  [[complement out, complement condition, a], [complement out, condition, b],
   [out, complement condition, complement a], [out, condition, complement b]]

private theorem models_cons_clause (value : Var → Bool) (lit : Literal Var) (rest : Clause Var) :
    modelsClause value (lit :: rest) ↔ holds value lit ∨ modelsClause value rest := by
  simp only [modelsClause, List.mem_cons]
  constructor
  · rintro ⟨x, rfl | hx, holdsX⟩
    · exact Or.inl holdsX
    · exact Or.inr ⟨x, hx, holdsX⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact ⟨lit, Or.inl rfl, h⟩
    · exact ⟨x, Or.inr hx, h⟩

private theorem models_cons_formula (value : Var → Bool) (c : Clause Var) (f : Formula Var) :
    modelsFormula value (c :: f) ↔ modelsClause value c ∧ modelsFormula value f := by
  simp [modelsFormula]

theorem andClauses_exact (value : Var → Bool) (out : Literal Var) (args : Clause Var) :
    modelsFormula value (andClauses out args) ↔
      (holds value out ↔ ∀ arg ∈ args, holds value arg) := by
  classical
  simp only [andClauses, models_cons_formula, models_cons_clause]
  have mapped : modelsClause value (args.map complement) ↔
      ∃ a ∈ args, ¬ holds value a := by
    constructor
    · rintro ⟨lit, hm, hv⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact ⟨a, ha, (complementIff value a).mp hv⟩
    · rintro ⟨a, ha, hv⟩
      exact ⟨complement a, List.mem_map.mpr ⟨a, ha, rfl⟩, (complementIff value a).mpr hv⟩
  have each : modelsFormula value (args.map fun arg => [complement out, arg]) ↔
      (∀ a ∈ args, ¬ holds value out ∨ holds value a) := by
    simp [modelsFormula, modelsClause, complementIff]
  rw [mapped, each]
  by_cases h : holds value out <;> simp [h]

theorem orClauses_exact (value : Var → Bool) (out : Literal Var) (args : Clause Var) :
    modelsFormula value (orClauses out args) ↔
      (holds value out ↔ ∃ arg ∈ args, holds value arg) := by
  classical
  simp only [orClauses, models_cons_formula, models_cons_clause, complementIff]
  have each : modelsFormula value (args.map fun arg => [out, complement arg]) ↔
      (∀ a ∈ args, holds value out ∨ ¬ holds value a) := by
    simp [modelsFormula, modelsClause, complementIff]
  rw [each]
  by_cases h : holds value out <;> simp [h, modelsClause]

theorem iffClauses_exact (value : Var → Bool) (out a b : Literal Var) :
    modelsFormula value (iffClauses out a b) ↔
      (holds value out ↔ (holds value a ↔ holds value b)) := by
  by_cases ho : holds value out <;> by_cases ha : holds value a <;>
    by_cases hb : holds value b <;>
    simp [iffClauses, modelsClause, modelsFormula,
      complementIff, ho, ha, hb]

theorem iteClauses_exact (value : Var → Bool) (out condition a b : Literal Var) :
    modelsFormula value (iteClauses out condition a b) ↔
      (holds value out ↔
        (holds value condition ∧ holds value a) ∨
        (¬ holds value condition ∧ holds value b)) := by
  by_cases ho : holds value out <;> by_cases hc : holds value condition <;>
    by_cases ha : holds value a <;> by_cases hb : holds value b <;>
    simp [iteClauses, modelsClause, modelsFormula,
      complementIff, ho, hc, ha, hb]

/-- A checked refutation starts with assumptions and can justify each unit
by a formula clause whose other literals are false under the current trail. -/
inductive Refutes (formula : Formula Var) : Clause Var → Prop where
  | assumptionsConflict {trail lit} :
      lit ∈ trail → complement lit ∈ trail → Refutes formula trail
  | conflict {clause trail} : clause ∈ formula →
      (∀ lit ∈ clause, complement lit ∈ trail) → Refutes formula trail
  | unit {clause trail lit} : clause ∈ formula → lit ∈ clause →
      (∀ other ∈ clause, other = lit ∨ complement other ∈ trail) →
      Refutes formula (lit :: trail) → Refutes formula trail

theorem refutationSound (value : Var → Bool) (formula : Formula Var) (trail : Clause Var)
    (proof : Refutes formula trail) :
    modelsFormula value formula → ¬ modelsAssignments value trail := by
  induction proof with
  | @assumptionsConflict trail lit positive negative =>
    intro _ assumptions
    exact (complementIff value lit).mp (assumptions _ negative) (assumptions _ positive)
  | conflict member opposites =>
    intro satisfies assumptions
    obtain ⟨lit, hm, ht⟩ := satisfies _ member
    exact (complementIff value lit).mp (assumptions _ (opposites lit hm)) ht
  | @unit clause prior unitLit member unitMember remaining _ ih =>
    intro satisfies assumptions
    obtain ⟨lit, hm, ht⟩ := satisfies _ member
    have forced : holds value unitLit := by
      rcases remaining lit hm with rfl | opposite
      · exact ht
      · exact False.elim ((complementIff value lit).mp (assumptions _ opposite) ht)
    apply ih satisfies
    intro l hl
    rcases List.mem_cons.mp hl with rfl | tail
    · exact forced
    · exact assumptions _ tail

/-- Reverse unit propagation entails the candidate clause. -/
theorem rupSound (formula : Formula Var) (candidate : Clause Var)
    (proof : Refutes formula (candidate.map complement)) :
    ∀ value, modelsFormula value formula → modelsClause value candidate := by
  classical
  intro value satisfies
  by_cases consequence : modelsClause value candidate
  · exact consequence
  · have negated : modelsAssignments value (candidate.map complement) := by
      intro l hl
      obtain ⟨lit, member, rfl⟩ := List.mem_map.mp hl
      apply (complementIff value lit).mpr
      intro holdsLit
      exact consequence ⟨lit, member, holdsLit⟩
    exact False.elim (refutationSound value formula _ proof satisfies negated)

inductive Certified (base : Formula Var) : Formula Var → Prop where
  | base : Certified base base
  | add : Certified base formula → Refutes formula (candidate.map complement) →
      Certified base (candidate :: formula)

/-- A verified sequence of learned clauses ending in a checked refutation
certifies unsatisfiability of the original propositional input. -/
theorem learnedPreserves (value : Var → Bool) (proof : Certified base final)
    (satisfies : modelsFormula value base) : modelsFormula value final := by
  induction proof with
  | base => exact satisfies
  | add _ step ih =>
    intro clause belongs
    rcases List.mem_cons.mp belongs with rfl | prior
    · exact rupSound _ _ step value ih
    · exact ih _ prior

theorem certifiedUnsat (certificate : Certified base final) (conflict : Refutes final []) :
    ¬ ∃ value, modelsFormula value base := by
  rintro ⟨value, baseHolds⟩
  exact refutationSound value final [] conflict (learnedPreserves value certificate baseHolds)
    (by intro lit impossible; simp at impossible)


/-- A nonempty final clause can close an assumptions query if all its
complements are present in the external assumptions for that query.
An empty final clause needs no assumptions. -/
theorem certifiedUnsatUnder {base final : Formula Var} (certificate : Certified base final)
    (candidate assumptions : Clause Var)
    (checkedFinal : Refutes final (candidate.map complement))
    (boundToQuery : ∀ lit ∈ candidate, complement lit ∈ assumptions) :
    ¬ ∃ value, modelsFormula value base ∧ modelsAssignments value assumptions := by
  rintro ⟨value, baseHolds, assumed⟩
  have learned := learnedPreserves value certificate baseHolds
  obtain ⟨lit, member, trueLit⟩ := rupSound final candidate checkedFinal value learned
  exact (complementIff value lit).mp (assumed _ (boundToQuery lit member)) trueLit

/-- Explicit clause indexes keep the trusted checker independent of a solver's
watch lists and propagation search. -/
inductive Hint (Var : Type)
  | clash (lit : Literal Var)
  | conflict (index : Nat)
  | unit (index : Nat) (lit : Literal Var) (next : Hint Var)

def checkTrace [DecidableEq Var] (formula : Formula Var) (trail : Clause Var) :
    Hint Var → Bool
  | .clash lit => decide (lit ∈ trail ∧ complement lit ∈ trail)
  | .conflict index =>
      match formula[index]? with
      | none => false
      | some clause => clause.all (fun lit => decide (complement lit ∈ trail))
  | .unit index lit next =>
      match formula[index]? with
      | none => false
      | some clause =>
        decide (lit ∈ clause) &&
        clause.all (fun other => decide (other = lit ∨ complement other ∈ trail)) &&
        checkTrace formula (lit :: trail) next

theorem checkTraceSound [DecidableEq Var] (formula : Formula Var) (hint : Hint Var)
    (trail : Clause Var) (checked : checkTrace formula trail hint = true) :
    Refutes formula trail := by
  induction hint generalizing trail with
  | clash lit =>
    have both : lit ∈ trail ∧ complement lit ∈ trail := by simpa [checkTrace] using checked
    exact .assumptionsConflict both.1 both.2
  | conflict index =>
    cases h : formula[index]? with
    | none => simp [checkTrace, h] at checked
    | some clause =>
      apply Refutes.conflict (List.mem_of_getElem? h)
      simpa [checkTrace, h, List.all_eq_true] using checked
  | unit index lit next ih =>
    cases h : formula[index]? with
    | none => simp [checkTrace, h] at checked
    | some clause =>
      simp only [checkTrace, h, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
      exact .unit (List.mem_of_getElem? h) checked.1.1 checked.1.2 (ih _ checked.2)

structure Step (Var : Type) where
  candidate : Clause Var
  hint : Hint Var

def checkSteps [DecidableEq Var] (formula : Formula Var) : List (Step Var) → Option (Formula Var)
  | [] => some formula
  | step :: rest =>
      if checkTrace formula (step.candidate.map complement) step.hint then
        checkSteps (step.candidate :: formula) rest
      else none

theorem checkStepsSound [DecidableEq Var] (formula final : Formula Var)
    (steps : List (Step Var)) (initial : Certified base formula)
    (checked : checkSteps formula steps = some final) :
    Certified base final := by
  induction steps generalizing formula with
  | nil =>
    simp [checkSteps] at checked
    exact checked ▸ initial
  | cons step tail ih =>
    by_cases valid : checkTrace formula (step.candidate.map complement) step.hint = true
    · have rest : checkSteps (step.candidate :: formula) tail = some final := by
        simpa [checkSteps, valid] using checked
      exact ih _ (.add initial (checkTraceSound _ _ _ valid)) rest
    · simp [checkSteps, valid] at checked

/-- Only the separately provided base formula and query assumptions are
trusted. A valid nonempty final clause must contradict those assumptions. -/
def checkUnsat [DecidableEq Var] (base : Formula Var) (assumptions : Clause Var)
    (learned : List (Step Var)) (final : Step Var) : Bool :=
  match checkSteps base learned with
  | none => false
  | some clauses =>
    final.candidate.all (fun lit => decide (complement lit ∈ assumptions)) &&
    checkTrace clauses (final.candidate.map complement) final.hint

theorem checkUnsatSound [DecidableEq Var] (base : Formula Var) (assumptions : Clause Var)
    (learned : List (Step Var)) (final : Step Var)
    (checked : checkUnsat base assumptions learned final = true) :
    ¬ ∃ value, modelsFormula value base ∧ modelsAssignments value assumptions := by
  cases computed : checkSteps base learned with
  | none => simp [checkUnsat, computed] at checked
  | some clauses =>
    simp only [checkUnsat, computed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
    exact certifiedUnsatUnder (checkStepsSound base clauses learned .base computed)
      final.candidate assumptions (checkTraceSound _ _ _ checked.2) checked.1

inductive MixedStep (Var : Type)
  | learn (step : Step Var)
  | theory (clause : Clause Var)

def checkMixed [DecidableEq Var] (checkTheory : Clause Var → Bool)
    (formula : Formula Var) : List (MixedStep Var) → Option (Formula Var)
  | [] => some formula
  | .learn step :: rest =>
      if checkTrace formula (step.candidate.map complement) step.hint then
        checkMixed checkTheory (step.candidate :: formula) rest
      else none
  | .theory clause :: rest =>
      if checkTheory clause then checkMixed checkTheory (clause :: formula) rest else none

/-- Connects the checked propositional trace to verified theories. The
callback must certify clauses for the same interpretation of atoms. -/
theorem checkMixedSound [DecidableEq Var] (checkTheory : Clause Var → Bool)
    (value : Var → Bool) (theorySound : ∀ clause, checkTheory clause = true → modelsClause value clause)
    (formula final : Formula Var) (steps : List (MixedStep Var))
    (initial : modelsFormula value formula)
    (checked : checkMixed checkTheory formula steps = some final) :
    modelsFormula value final := by
  induction steps generalizing formula with
  | nil =>
    simp [checkMixed] at checked
    exact checked ▸ initial
  | cons entry rest ih =>
    cases entry with
    | learn step =>
      by_cases valid : checkTrace formula (step.candidate.map complement) step.hint = true
      · have restOk : checkMixed checkTheory (step.candidate :: formula) rest = some final := by
          simpa [checkMixed, valid] using checked
        apply ih _ _ restOk
        intro clause inList
        rcases List.mem_cons.mp inList with rfl | old
        · exact rupSound _ _ (checkTraceSound _ _ _ valid) value initial
        · exact initial _ old
      · simp [checkMixed, valid] at checked
    | theory clause =>
      by_cases valid : checkTheory clause = true
      · have restOk : checkMixed checkTheory (clause :: formula) rest = some final := by
          simpa [checkMixed, valid] using checked
        apply ih _ _ restOk
        intro c inList
        rcases List.mem_cons.mp inList with rfl | old
        · exact theorySound _ valid
        · exact initial _ old
      · simp [checkMixed, valid] at checked

theorem mixedUnsatSound [DecidableEq Var] (checkTheory : Clause Var → Bool)
    (allowed : (Var → Bool) → Prop)
    (theorySound : ∀ value, allowed value → ∀ clause, checkTheory clause = true → modelsClause value clause)
    (base final : Formula Var) (steps : List (MixedStep Var)) (assumptions : Clause Var)
    (closing : Step Var)
    (checked : checkMixed checkTheory base steps = some final)
    (finalChecked : checkUnsat final assumptions [] closing = true) :
    ¬ ∃ value, allowed value ∧ modelsFormula value base ∧ modelsAssignments value assumptions := by
  rintro ⟨value, allowedValue, baseHolds, assumes⟩
  have finalHolds := checkMixedSound checkTheory value (theorySound value allowedValue)
    base final steps baseHolds checked
  exact checkUnsatSound final assumptions [] closing finalChecked ⟨value, finalHolds, assumes⟩

def p : Literal Nat := ⟨0, true⟩
def np : Literal Nat := complement p

example : checkUnsat [[p], [np]] [] [] ⟨[], .unit 0 p (.conflict 1)⟩ = true := by decide
example : checkUnsat [[p]] [np] [] ⟨[p], .conflict 0⟩ = true := by decide
example : checkUnsat [[p]] [] [] ⟨[p], .conflict 0⟩ = false := by decide
example : checkUnsat [[p]] [] [] ⟨[], .conflict 10⟩ = false := by decide

end SML.RupSoundness

namespace SML.RupSoundness.BooleanCircuit

def read (value : Nat → Bool) (lit : Literal Nat) : Bool :=
  value lit.var == lit.positive

theorem read_true (value : Nat → Bool) (lit : Literal Nat) :
    read value lit = true ↔ holds value lit := by
  simp [read, holds]

inductive Gate where
  | constantTrue
  | all (args : Clause Nat)
  | any (args : Clause Nat)
  | iff (a b : Literal Nat)
  | ite (condition a b : Literal Nat)
  deriving DecidableEq

def Gate.inputs : Gate → Clause Nat
  | .constantTrue => []
  | .all args | .any args => args
  | .iff a b => [a, b]
  | .ite c a b => [c, a, b]

def Gate.eval (value : Nat → Bool) : Gate → Bool
  | .constantTrue => true
  | .all args => args.all (read value)
  | .any args => args.any (read value)
  | .iff a b => read value a == read value b
  | .ite c a b => if read value c then read value a else read value b

def Gate.clauses (output : Nat) : Gate → Formula Nat
  | .constantTrue => [[⟨output, true⟩]]
  | .all args =>
    let out : Literal Nat := ⟨output, true⟩
    args.map (fun arg => [complement out, arg]) ++ [out :: args.map complement]
  | .any args =>
    let out : Literal Nat := ⟨output, true⟩
    args.map (fun arg => [out, complement arg]) ++ [complement out :: args]
  | .iff a b => iffClauses ⟨output, true⟩ a b
  | .ite c a b => iteClauses ⟨output, true⟩ c a b

private theorem bool_eq_of_true_iff (a b : Bool) : (a = true ↔ b = true) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem clause_order (value : Nat → Bool) (first : Clause Nat) (rest : Formula Nat) :
    modelsFormula value (rest ++ [first]) ↔ modelsFormula value (first :: rest) := by
  simp [modelsFormula, List.mem_append, or_comm]

theorem gate_exact (value : Nat → Bool) (output : Nat) (gate : Gate) :
    modelsFormula value (gate.clauses output) ↔ value output = gate.eval value := by
  cases gate with
  | constantTrue => simp [Gate.clauses, Gate.eval, modelsFormula, modelsClause, holds]
  | all args =>
    rw [Gate.clauses, clause_order, ← andClauses, andClauses_exact]
    change ((value output = true) ↔ ∀ arg ∈ args, holds value arg) ↔ _
    rw [← bool_eq_of_true_iff (value output) (Gate.eval value (.all args))]
    simp only [Gate.eval, List.all_eq_true, read_true]
  | any args =>
    rw [Gate.clauses, clause_order, ← orClauses, orClauses_exact]
    change ((value output = true) ↔ ∃ a ∈ args, holds value a) ↔ _
    rw [← bool_eq_of_true_iff (value output) (Gate.eval value (.any args))]
    simp only [Gate.eval, List.any_eq_true, read_true]
  | iff a b =>
    rw [Gate.clauses, iffClauses_exact]
    change ((value output = true) ↔ (holds value a ↔ holds value b)) ↔ _
    rw [← bool_eq_of_true_iff (value output) (Gate.eval value (.iff a b))]
    simp only [Gate.eval, beq_iff_eq, ← read_true, bool_eq_of_true_iff]
  | ite condition a b =>
    rw [Gate.clauses, iteClauses_exact]
    change ((value output = true) ↔ _) ↔ _
    rw [← bool_eq_of_true_iff (value output) (Gate.eval value (.ite condition a b))]
    simp only [Gate.eval, ← read_true]
    cases read value condition <;> simp

theorem gate_eval_congr (gate : Gate) (v w : Nat → Bool)
    (agree : ∀ lit ∈ gate.inputs, v lit.var = w lit.var) :
    gate.eval v = gate.eval w := by
  have readAgree (lit : Literal Nat) (member : lit ∈ gate.inputs) :
      read v lit = read w lit := by simp only [read, agree lit member]
  cases gate with
  | constantTrue => rfl
  | all args =>
    apply (bool_eq_of_true_iff _ _).mp
    simp only [Gate.eval, List.all_eq_true]
    exact ⟨fun h x hx => (readAgree x hx).symm ▸ h x hx,
      fun h x hx => (readAgree x hx) ▸ h x hx⟩
  | any args =>
    apply (bool_eq_of_true_iff _ _).mp
    simp only [Gate.eval, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hv⟩
      exact ⟨x, hx, (readAgree x hx).symm ▸ hv⟩
    · rintro ⟨x, hx, hw⟩
      exact ⟨x, hx, (readAgree x hx) ▸ hw⟩
  | iff a b =>
    simp only [Gate.eval]
    rw [readAgree a (by simp [Gate.inputs]), readAgree b (by simp [Gate.inputs])]
  | ite c a b =>
    simp only [Gate.eval]
    rw [readAgree c (by simp [Gate.inputs]), readAgree a (by simp [Gate.inputs]),
      readAgree b (by simp [Gate.inputs])]

/-- Atom identifiers occupy the initial prefix. Following gates use
consecutive, fresh identifiers and can refer to any prior literal. -/
def Ordered (next : Nat) : List Gate → Prop
  | [] => True
  | gate :: rest => (∀ lit ∈ gate.inputs, lit.var < next) ∧ Ordered (next + 1) rest

def checkOrder (next : Nat) : List Gate → Bool
  | [] => true
  | gate :: rest => gate.inputs.all (fun lit => decide (lit.var < next)) &&
      checkOrder (next + 1) rest

theorem checkOrder_exact (next : Nat) (gates : List Gate) :
    checkOrder next gates = true ↔ Ordered next gates := by
  induction gates generalizing next with
  | nil => simp [checkOrder, Ordered]
  | cons gate rest ih =>
    simp [checkOrder, Ordered, Bool.and_eq_true, List.all_eq_true, ih]

def encode (next : Nat) : List Gate → Formula Nat
  | [] => []
  | gate :: rest => gate.clauses next ++ encode (next + 1) rest

def write (value : Nat → Bool) (output : Nat) (bit : Bool) : Nat → Bool :=
  fun i => if i = output then bit else value i

def evaluate (next : Nat) (value : Nat → Bool) : List Gate → Nat → Bool
  | [] => value
  | gate :: rest => evaluate (next + 1) (write value next (gate.eval value)) rest

theorem evaluate_preserves_inputs (next : Nat) (value : Nat → Bool) (gates : List Gate)
    (i : Nat) (input : i < next) : evaluate next value gates i = value i := by
  induction gates generalizing next value with
  | nil => rfl
  | cons gate rest ih =>
    rw [evaluate, ih _ _ (by omega)]
    simp [write, show i ≠ next by omega]

/-- A gate found at an allocated identifier contributes all of its own clauses
to the encoding, even when later gates reuse its output. -/
def gateAt (next : Nat) (gates : List Gate) (id : Nat) : Option Gate :=
  if next ≤ id then gates[id - next]? else none

private theorem models_append (value : Nat → Bool) (left right : Formula Nat) :
    modelsFormula value (left ++ right) ↔ modelsFormula value left ∧ modelsFormula value right := by
  simp [modelsFormula, List.mem_append, or_imp, forall_and]

theorem encoded_gate_value (next : Nat) (gates : List Gate) (id : Nat) (gate : Gate)
    (value : Nat → Bool) (model : modelsFormula value (encode next gates))
    (found : gateAt next gates id = some gate) :
    value id = gate.eval value := by
  induction gates generalizing next with
  | nil => simp [gateAt] at found
  | cons first rest ih =>
    by_cases before : id < next
    · simp [gateAt, show ¬ next ≤ id by omega] at found
    · rcases Nat.eq_or_lt_of_le (show next ≤ id by omega) with rfl | after
      · have equal : first = gate := by simpa [gateAt] using found
        subst first
        exact (gate_exact _ _ _).mp ((models_append _ _ _).mp model).1
      · apply ih (next + 1) ((models_append _ _ _).mp model).2
        have offset : id - next = (id - (next + 1)) + 1 := by omega
        simpa [gateAt, show next ≤ id by omega, show next + 1 ≤ id by omega, offset] using found

theorem evaluate_models (next : Nat) (value : Nat → Bool) (gates : List Gate)
    (ordered : Ordered next gates) : modelsFormula (evaluate next value gates) (encode next gates) := by
  induction gates generalizing next value with
  | nil => simp [encode, modelsFormula]
  | cons gate rest ih =>
    obtain ⟨earlier, orderedRest⟩ := ordered
    let updated := write value next (gate.eval value)
    let result := evaluate (next + 1) updated rest
    change modelsFormula result (gate.clauses next ++ encode (next + 1) rest)
    rw [models_append, gate_exact]
    refine ⟨?_, ih _ _ orderedRest⟩
    have same : gate.eval result = gate.eval value := by
      apply gate_eval_congr
      intro lit member
      have h := earlier lit member
      rw [show result lit.var = updated lit.var from
        evaluate_preserves_inputs _ _ _ _ (by omega)]
      simp [updated, write, show lit.var ≠ next by omega]
    rw [same, show result next = updated next from
      evaluate_preserves_inputs _ _ _ _ (by omega)]
    simp [updated, write]

/-- Every model of the clauses agrees with circuit evaluation on the input
prefix and all allocated gate identifiers. -/
theorem models_unique (next : Nat) (input model : Nat → Bool) (gates : List Gate)
    (ordered : Ordered next gates) (agrees : ∀ i, i < next → model i = input i)
    (satisfies : modelsFormula model (encode next gates)) (i : Nat)
    (allocated : i < next + gates.length) :
    model i = evaluate next input gates i := by
  induction gates generalizing next input with
  | nil => exact agrees i (by simpa using allocated)
  | cons gate rest ih =>
    obtain ⟨earlier, orderedRest⟩ := ordered
    simp only [encode, models_append, gate_exact] at satisfies
    have same : gate.eval model = gate.eval input :=
      gate_eval_congr gate model input fun lit h => agrees _ (earlier lit h)
    rw [evaluate]
    apply ih _ _ orderedRest _ satisfies.2 (by simp at allocated ⊢; omega)
    intro j hj
    by_cases atGate : j = next
    · subst j
      simpa only [write, if_pos rfl, same] using satisfies.1
    · rw [write, if_neg atGate]
      exact agrees j (by omega)

/-- Asserting the signed root literal makes the generated clauses satisfiable
under the given inputs exactly when the circuit evaluates that literal to true. -/
theorem assert_root_exact (next : Nat) (input : Nat → Bool) (gates : List Gate)
    (root : Literal Nat) (ordered : Ordered next gates) (allocated : root.var < next + gates.length) :
    (∃ model, (∀ i, i < next → model i = input i) ∧
      modelsFormula model ([root] :: encode next gates)) ↔
      read (evaluate next input gates) root = true := by
  constructor
  · rintro ⟨model, agrees, hm⟩
    obtain ⟨rootTrue, rest⟩ := (models_cons_formula _ _ _).mp hm
    have readModel : read model root = true := by
      rw [read_true]
      simpa [modelsClause] using rootTrue
    simpa only [read, models_unique next input model gates ordered agrees rest root.var allocated]
      using readModel
  · intro evalTrue
    refine ⟨evaluate next input gates, fun i h => evaluate_preserves_inputs _ _ _ i h, ?_⟩
    exact (models_cons_formula _ _ _).mpr
      ⟨⟨root, by simp, (read_true _ _).mp evalTrue⟩, evaluate_models _ _ _ ordered⟩

/-- A checked refutation of the circuit clauses under the asserted root
implies that no input assignment can make the circuit's root true. -/
theorem checked_root_unsat (next : Nat) (gates : List Gate)
    (root : Literal Nat) (ordered : Ordered next gates)
    (learned : List (Step Nat)) (final : Step Nat)
    (checked : checkUnsat (encode next gates) [root] learned final = true) :
    ∀ input, read (evaluate next input gates) root = false := by
  intro input
  cases bit : read (evaluate next input gates) root with
  | false => rfl
  | true =>
    exfalso
    apply checkUnsatSound _ _ _ _ checked
    refine ⟨evaluate next input gates, evaluate_models _ _ _ ordered, ?_⟩
    intro literal member
    have eq : literal = root := by simpa using member
    subst literal
    exact (read_true _ _).mp bit

def checkCircuitUnsat (next : Nat) (gates : List Gate) (root : Literal Nat)
    (learned : List (Step Nat)) (final : Step Nat) : Bool :=
  checkOrder next gates && decide (root.var < next + gates.length) &&
    checkUnsat (encode next gates) [root] learned final

theorem checkCircuitUnsat_sound (next : Nat) (gates : List Gate) (root : Literal Nat)
    (learned : List (Step Nat)) (final : Step Nat)
    (checked : checkCircuitUnsat next gates root learned final = true) :
    ∀ input, read (evaluate next input gates) root = false := by
  simp only [checkCircuitUnsat, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked_root_unsat next gates root ((checkOrder_exact _ _).mp checked.1.1)
    learned final checked.2

end SML.RupSoundness.BooleanCircuit

namespace SML.RupSoundness.Watched

def falsified [DecidableEq Var] (trail : Clause Var) (lit : Literal Var) : Bool :=
  decide (complement lit ∈ trail)

/-- Swap out the failed watch using the first tail literal that is not
false. Keep the failed literal in the slot vacated by that replacement. -/
def replace [DecidableEq Var] (trail : Clause Var) (failed : Literal Var) :
    Clause Var → Option (Literal Var × Clause Var)
  | [] => none
  | lit :: rest =>
    if falsified trail lit then
      (replace trail failed rest).map (fun (replacement, updated) => (replacement, lit :: updated))
    else some (lit, failed :: rest)

theorem replace_none_iff [DecidableEq Var] (trail : Clause Var) (failed : Literal Var)
    (rest : Clause Var) :
    replace trail failed rest = none ↔ ∀ lit ∈ rest, complement lit ∈ trail := by
  induction rest with
  | nil => simp [replace]
  | cons lit rest ih =>
    by_cases hf : complement lit ∈ trail
    · simp [replace, falsified, hf, ih]
    · simp [replace, falsified, hf]

theorem replace_sound [DecidableEq Var] (trail : Clause Var) (failed : Literal Var)
    (rest : Clause Var) (replacement : Literal Var) (updated : Clause Var)
    (computed : replace trail failed rest = some (replacement, updated)) :
    (replacement :: updated).Perm (failed :: rest) ∧
      complement replacement ∉ trail := by
  induction rest generalizing replacement updated with
  | nil => simp [replace] at computed
  | cons lit rest ih =>
    by_cases hf : complement lit ∈ trail
    · cases h : replace trail failed rest with
      | none => simp [replace, falsified, hf, h] at computed
      | some result =>
        obtain ⟨candidate, tail⟩ := result
        have equal : (candidate, lit :: tail) = (replacement, updated) := by
          simpa [replace, falsified, hf, h] using computed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
        obtain ⟨permutation, openLiteral⟩ := ih candidate tail h
        exact ⟨(List.Perm.swap lit candidate tail).trans
          ((permutation.cons lit).trans (List.Perm.swap failed lit rest)), openLiteral⟩
    · have equal : (lit, failed :: rest) = (replacement, updated) := by
        simpa [replace, falsified, hf] using computed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
      exact ⟨List.Perm.swap failed lit rest, hf⟩

inductive Result (Var : Type)
  | satisfied
  | moved (replacement : Literal Var) (updatedTail : Clause Var)
  | unit (lit : Literal Var)
  | conflict

/-- Dispatch the watched-clause case after orienting the failed literal
to the second slot, as in Clauses.propagate in check-unsat.cjs. -/
def inspect [DecidableEq Var] (trail : Clause Var) (other failed : Literal Var)
    (rest : Clause Var) : Result Var :=
  if other ∈ trail then .satisfied
  else match replace trail failed rest with
    | some (replacement, tail) => .moved replacement tail
    | none => if falsified trail other then .conflict else .unit other

/-- This specification covers all four outcomes. In the moving case the
new watched clause has exactly the same literals with multiplicities. -/
theorem inspect_sound [DecidableEq Var] (trail : Clause Var) (other failed : Literal Var)
    (rest : Clause Var) (triggered : complement failed ∈ trail) :
    match inspect trail other failed rest with
    | .satisfied => other ∈ trail
    | .moved replacement updated =>
      (other :: replacement :: updated).Perm (other :: failed :: rest) ∧
        complement replacement ∉ trail
    | .unit lit =>
      lit = other ∧ lit ∉ trail ∧ complement lit ∉ trail ∧
        ∀ x ∈ other :: failed :: rest, x = lit ∨ complement x ∈ trail
    | .conflict => ∀ x ∈ other :: failed :: rest, complement x ∈ trail := by
  by_cases positive : other ∈ trail
  · simp [inspect, positive]
  · cases replacement : replace trail failed rest with
    | some result =>
      obtain ⟨lit, updated⟩ := result
      obtain ⟨perm, notFalse⟩ := replace_sound trail failed rest lit updated replacement
      simpa [inspect, positive, replacement] using And.intro (perm.cons other) notFalse
    | none =>
      have tailFalse := (replace_none_iff trail failed rest).mp replacement
      by_cases negative : complement other ∈ trail
      · simp only [inspect, positive, replacement, falsified, decide_eq_true_eq, if_true, if_false, negative]
        intro lit member
        rcases List.mem_cons.mp member with rfl | member
        · exact negative
        rcases List.mem_cons.mp member with rfl | member
        · exact triggered
        · exact tailFalse lit member
      · have outcome : inspect trail other failed rest = .unit other := by
          simp [inspect, positive, replacement, falsified, negative]
        rw [outcome]
        refine ⟨rfl, positive, negative, ?_⟩
        intro lit member
        rcases List.mem_cons.mp member with rfl | member
        · exact Or.inl rfl
        rcases List.mem_cons.mp member with rfl | member
        · exact Or.inr triggered
        · exact Or.inr (tailFalse lit member)

/-- A mutable watched view can be related back to the original logical
clause by a checked permutation. Moving watches need not add proof steps. -/
theorem unit_after_permutation [DecidableEq Var] (formula : Formula Var) (trail : Clause Var)
    (clause : Clause Var) (other failed lit : Literal Var) (rest : Clause Var)
    (member : clause ∈ formula) (perm : (other :: failed :: rest).Perm clause)
    (triggered : complement failed ∈ trail)
    (recognized : inspect trail other failed rest = .unit lit)
    (later : Refutes formula (lit :: trail)) : Refutes formula trail := by
  have valid := inspect_sound trail other failed rest triggered
  rw [recognized] at valid
  exact .unit member (perm.mem_iff.mp (List.mem_cons.mpr (Or.inl valid.1)))
    (fun x hx => valid.2.2.2 x (perm.mem_iff.mpr hx)) later

theorem conflict_after_permutation [DecidableEq Var] (formula : Formula Var) (trail : Clause Var)
    (clause : Clause Var) (other failed : Literal Var) (rest : Clause Var)
    (member : clause ∈ formula) (perm : (other :: failed :: rest).Perm clause)
    (triggered : complement failed ∈ trail)
    (recognized : inspect trail other failed rest = .conflict) :
    Refutes formula trail := by
  have valid := inspect_sound trail other failed rest triggered
  rw [recognized] at valid
  exact .conflict member (fun x hx => valid x (perm.mem_iff.mpr hx))

/-- A recorded propagation reason carries a stable clause index and the
watch layout at the moment of propagation. -/
structure Reason (Var : Type) where
  index : Nat
  other : Literal Var
  failed : Literal Var
  tail : Clause Var

def Reason.check [DecidableEq Var] (reason : Reason Var) (formula : Formula Var)
    (trail : Clause Var) : Bool :=
  match formula[reason.index]? with
  | none => false
  | some clause =>
    decide ((reason.other :: reason.failed :: reason.tail).Perm clause) &&
      falsified trail reason.failed

theorem Reason.check_sound [DecidableEq Var] (reason : Reason Var) (formula : Formula Var)
    (trail : Clause Var) (checked : reason.check formula trail = true) :
    ∃ clause ∈ formula, (reason.other :: reason.failed :: reason.tail).Perm clause ∧
      complement reason.failed ∈ trail := by
  cases atIndex : formula[reason.index]? with
  | none => simp [Reason.check, atIndex] at checked
  | some clause =>
    simp only [Reason.check, atIndex, falsified, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨clause, List.mem_of_getElem? atIndex, checked⟩

inductive Trace (Var : Type)
  | clash (lit : Literal Var)
  | unit (reason : Reason Var) (next : Trace Var)
  | conflict (reason : Reason Var)
  | clauseConflict (index : Nat)

def checkWatchedTrace [DecidableEq Var] (formula : Formula Var) (trail : Clause Var) :
    Trace Var → Bool
  | .clash lit => decide (lit ∈ trail ∧ complement lit ∈ trail)
  | .unit reason next =>
    reason.check formula trail &&
      match inspect trail reason.other reason.failed reason.tail with
      | .unit lit => checkWatchedTrace formula (lit :: trail) next
      | _ => false
  | .conflict reason =>
    reason.check formula trail &&
      match inspect trail reason.other reason.failed reason.tail with
      | .conflict => true
      | _ => false
  | .clauseConflict index =>
    match formula[index]? with
    | none => false
    | some clause => clause.all (falsified trail)

theorem checkWatchedTrace_sound [DecidableEq Var] (formula : Formula Var) (trail : Clause Var)
    (trace : Trace Var) (checked : checkWatchedTrace formula trail trace = true) :
    Refutes formula trail := by
  induction trace generalizing trail with
  | clash lit =>
    obtain ⟨pos, neg⟩ : lit ∈ trail ∧ complement lit ∈ trail := by simpa [checkWatchedTrace] using checked
    exact .assumptionsConflict pos neg
  | unit reason next ih =>
    simp only [checkWatchedTrace, Bool.and_eq_true] at checked
    obtain ⟨clause, member, perm, triggered⟩ := reason.check_sound formula trail checked.1
    cases result : inspect trail reason.other reason.failed reason.tail <;>
      simp [result] at checked
    case unit lit =>
      exact unit_after_permutation formula trail clause _ _ lit _ member perm triggered result (ih _ checked.2)
  | conflict reason =>
    simp only [checkWatchedTrace, Bool.and_eq_true] at checked
    obtain ⟨clause, member, perm, triggered⟩ := reason.check_sound formula trail checked.1
    cases result : inspect trail reason.other reason.failed reason.tail <;>
      simp [result] at checked
    exact conflict_after_permutation formula trail clause _ _ _ member perm triggered result
  | clauseConflict index =>
    cases found : formula[index]? with
    | none => simp [checkWatchedTrace, found] at checked
    | some clause =>
      simp only [checkWatchedTrace, found, List.all_eq_true, falsified, decide_eq_true_eq] at checked
      exact .conflict (List.mem_of_getElem? found) checked

theorem watched_rup_sound [DecidableEq Var] (formula : Formula Var) (candidate : Clause Var)
    (trace : Trace Var) (checked : checkWatchedTrace formula (candidate.map complement) trace = true)
    (value : Var → Bool) (model : modelsFormula value formula) :
    modelsClause value candidate :=
  rupSound _ _ (checkWatchedTrace_sound _ _ _ checked) value model

section WatchExamples

private def b : Literal Nat := ⟨1, true⟩

private def swappedTrace (index : Nat) : Trace Nat :=
  .unit ⟨index, b, np, []⟩ (.conflict ⟨1, np, complement b, []⟩)

#guard checkWatchedTrace [[np, b], [complement b, np]] [p] (swappedTrace 0)
#guard !checkWatchedTrace [[np, b], [complement b, np]] [p] (swappedTrace 1)

#guard match inspect [p] b np [np, p] with
  | .moved replacement tail => replacement == p && tail == [np, np]
  | _ => false

end WatchExamples

end SML.RupSoundness.Watched

namespace SML.RupSoundness.Watched.Rollback

abbrev Store (Var : Type) := Var → Option Bool

def set [DecidableEq Var] (store : Store Var) (var : Var) (bit : Option Bool) : Store Var :=
  fun id => if id = var then bit else store id

/-- Appending temporary assignments may only write variables that are not
already assigned, as in the zero-valued branch of Clauses.rup. -/
def pushFresh [DecidableEq Var] (store : Store Var) : Clause Var → Option (Store Var)
  | [] => some store
  | lit :: rest =>
    if store lit.var = none then pushFresh (set store lit.var (some lit.positive)) rest
    else none

/-- The right fold deletes in reverse append order, as trail.pop does. -/
def pop [DecidableEq Var] (store : Store Var) (temporary : Clause Var) : Store Var :=
  temporary.foldr (fun lit current => set current lit.var none) store

private theorem erase_written [DecidableEq Var] (store : Store Var) (var : Var) (bit : Bool)
    (fresh : store var = none) : set (set store var (some bit)) var none = store := by
  funext id
  by_cases same : id = var
  · subst id
    simp [set, fresh]
  · simp [set, same]

theorem pop_pushFresh [DecidableEq Var] (before after : Store Var) (temporary : Clause Var)
    (pushed : pushFresh before temporary = some after) :
    pop after temporary = before := by
  induction temporary generalizing before with
  | nil => simpa [pushFresh, pop, eq_comm] using pushed
  | cons lit rest ih =>
    by_cases fresh : before lit.var = none
    · have tail : pushFresh (set before lit.var (some lit.positive)) rest = some after := by
        simpa [pushFresh, fresh] using pushed
      change set (pop after rest) lit.var none = before
      rw [ih _ tail, erase_written _ _ _ fresh]
    · simp [pushFresh, fresh] at pushed

/-- The assignment map and the chronological trail encode the same
partial assignment, including the absence of an entry for unassigned IDs. -/
def Matches (store : Store Var) (trail : Clause Var) : Prop :=
  ∀ lit, store lit.var = some lit.positive ↔ lit ∈ trail

private theorem append_matches [DecidableEq Var] (store : Store Var) (trail : Clause Var)
    (lit : Literal Var) (consistent : Matches store trail) (fresh : store lit.var = none) :
    Matches (set store lit.var (some lit.positive)) (trail ++ [lit]) := by
  intro candidate
  by_cases same : candidate.var = lit.var
  · have absent : candidate ∉ trail := by
      intro member
      have assigned := (consistent candidate).mpr member
      rw [same, fresh] at assigned
      contradiction
    simp only [set, same, if_true, Option.some.injEq, List.mem_append, List.mem_singleton, absent, false_or]
    constructor
    · intro bit
      cases candidate
      cases lit
      simp_all
    · intro equal
      rw [equal]
  · have different : candidate ≠ lit := fun h => same (congrArg Literal.var h)
    simp [set, same, different, consistent candidate]

theorem pushFresh_matches [DecidableEq Var] (before after : Store Var)
    (trail temporary : Clause Var) (consistent : Matches before trail)
    (pushed : pushFresh before temporary = some after) :
    Matches after (trail ++ temporary) := by
  induction temporary generalizing before trail with
  | nil =>
    have equal : before = after := by simpa [pushFresh] using pushed
    simpa [← equal] using consistent
  | cons lit rest ih =>
    by_cases fresh : before lit.var = none
    · have tail : pushFresh (set before lit.var (some lit.positive)) rest = some after := by
        simpa [pushFresh, fresh] using pushed
      have extended := ih _ (trail ++ [lit]) (append_matches before trail lit consistent fresh) tail
      simpa [List.append_assoc] using extended
    · simp [pushFresh, fresh] at pushed

structure Queue (Var : Type) where
  store : Store Var
  trail : Clause Var
  qhead : Nat

structure Checkpoint where
  mark : Nat
  qhead : Nat

def Queue.checkpoint (queue : Queue Var) : Checkpoint :=
  ⟨queue.trail.length, queue.qhead⟩

def rollback [DecidableEq Var] (saved : Checkpoint) (queue : Queue Var) : Queue Var :=
  ⟨pop queue.store (queue.trail.drop saved.mark), queue.trail.take saved.mark,
    min saved.qhead saved.mark⟩

/-- Restore the original assignment, chronological trail and queue cursor.
Propagation may have advanced the live cursor before rollback. -/
theorem rollback_exact [DecidableEq Var] (before after : Queue Var) (temporary : Clause Var)
    (cursorValid : before.qhead ≤ before.trail.length)
    (trailExtended : after.trail = before.trail ++ temporary)
    (pushed : pushFresh before.store temporary = some after.store) :
    rollback before.checkpoint after = before := by
  unfold rollback Queue.checkpoint
  simp only [trailExtended, List.drop_left, List.take_left, Nat.min_eq_left cursorValid]
  rw [pop_pushFresh _ _ _ pushed]

def dequeue (queue : Queue Var) : Option (Literal Var × Queue Var) :=
  queue.trail[queue.qhead]?.map (fun lit => (lit, { queue with qhead := queue.qhead + 1 }))

theorem dequeue_advances (queue next : Queue Var) (lit : Literal Var)
    (popped : dequeue queue = some (lit, next)) :
    next.store = queue.store ∧ next.trail = queue.trail ∧
      next.qhead = queue.qhead + 1 ∧ next.qhead ≤ next.trail.length := by
  cases atHead : queue.trail[queue.qhead]? with
  | none => simp [dequeue, atHead] at popped
  | some found =>
    have eq : (found, { queue with qhead := queue.qhead + 1 }) = (lit, next) := by
      simpa [dequeue, atHead] using popped
    have cursor : queue.qhead < queue.trail.length := by
      by_cases h : queue.qhead < queue.trail.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at atHead
        contradiction
    rw [← (Prod.mk.inj eq).2]
    refine ⟨rfl, rfl, rfl, ?_⟩
    change queue.qhead + 1 ≤ queue.trail.length
    omega

/-- Prepare the assumptions for a RUP probe. Already true literals do
not need fresh entries. A false literal gives an immediate conflict. -/
def prepare [DecidableEq Var] (store : Store Var) :
    Clause Var → Option (Store Var × Clause Var)
  | [] => some (store, [])
  | lit :: rest =>
    match store lit.var with
    | none =>
      (prepare (set store lit.var (some lit.positive)) rest).map
        (fun (final, appended) => (final, lit :: appended))
    | some bit => if bit = lit.positive then prepare store rest else none

private theorem assignments_append (value : Var → Bool) (a b : Clause Var) :
    modelsAssignments value (a ++ b) ↔ modelsAssignments value a ∧ modelsAssignments value b := by
  simp [modelsAssignments, List.mem_append, or_imp, forall_and]

private theorem ignore_assigned (value : Var → Bool) (trail rest : Clause Var)
    (lit : Literal Var) (member : lit ∈ trail) :
    modelsAssignments value (trail ++ lit :: rest) ↔ modelsAssignments value (trail ++ rest) := by
  rw [assignments_append, assignments_append]
  constructor
  · rintro ⟨root, extra⟩
    exact ⟨root, fun x hx => extra x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨root, extra⟩
    refine ⟨root, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | restMember
    · exact root x member
    · exact extra x restMember

/-- Successful preparation preserves exactly the models of the full
assumption list and records only fresh writes. Failure means the root
trail and the requested assumptions are inconsistent. -/
theorem prepare_exact [DecidableEq Var] (store : Store Var) (trail assumptions : Clause Var)
    (consistent : Matches store trail) (value : Var → Bool) :
    match prepare store assumptions with
    | none => ¬ modelsAssignments value (trail ++ assumptions)
    | some (final, appended) =>
      pushFresh store appended = some final ∧
        (modelsAssignments value (trail ++ appended) ↔ modelsAssignments value (trail ++ assumptions)) := by
  induction assumptions generalizing store trail with
  | nil => simp [prepare, pushFresh]
  | cons lit rest ih =>
    cases assigned : store lit.var with
    | none =>
      let updated := set store lit.var (some lit.positive)
      have preserved : Matches updated (trail ++ [lit]) :=
        append_matches store trail lit consistent assigned
      have tail := ih updated (trail ++ [lit]) preserved
      cases result : prepare updated rest with
      | none =>
        simp only [result, List.append_assoc, List.singleton_append] at tail
        simpa [prepare, assigned, updated, result] using tail
      | some pair =>
        obtain ⟨final, appended⟩ := pair
        simp only [result, List.append_assoc, List.singleton_append] at tail
        simpa [prepare, assigned, pushFresh, updated, result] using tail
    | some bit =>
      by_cases equal : bit = lit.positive
      · have member : lit ∈ trail := (consistent lit).mp (by simpa [equal] using assigned)
        have same := ignore_assigned value trail rest lit member
        have tail := ih store trail consistent
        cases result : prepare store rest with
        | none =>
          simp only [result] at tail
          simpa [prepare, assigned, equal, result] using fun h => tail (same.mp h)
        | some pair =>
          obtain ⟨final, appended⟩ := pair
          simp only [result] at tail
          simpa [prepare, assigned, equal, result] using ⟨tail.1, tail.2.trans same.symm⟩
      · have opposite : complement lit ∈ trail := by
          apply (consistent (complement lit)).mp
          have bitEq : bit = !lit.positive := by
            cases bit <;> cases h : lit.positive <;> simp_all
          simpa [complement, bitEq] using assigned
        simp only [prepare, assigned, if_neg equal]
        intro model
        have root := (assignments_append _ _ _).mp model
        exact (complementIff value lit).mp (root.1 _ opposite) (root.2 _ (by simp))

def checkProbeRup [DecidableEq Var] (formula : Formula Var) (store : Store Var)
    (trail candidate : Clause Var) (trace : Trace Var) : Bool :=
  match prepare store (candidate.map complement) with
  | none => true
  | some (_, appended) => checkWatchedTrace formula (trail ++ appended) trace

/-- The saved root trail must be a consequence of the clause database.
The probe may then close immediately or with a checked propagation trace. -/
theorem checkProbeRup_sound [DecidableEq Var] (formula : Formula Var) (store : Store Var)
    (trail candidate : Clause Var) (trace : Trace Var)
    (consistent : Matches store trail)
    (rootSound : ∀ value, modelsFormula value formula → modelsAssignments value trail)
    (checked : checkProbeRup formula store trail candidate trace = true) :
    ∀ value, modelsFormula value formula → modelsClause value candidate := by
  classical
  intro value model
  by_cases satisfied : modelsClause value candidate
  · exact satisfied
  exfalso
  have assumeNegation : modelsAssignments value (candidate.map complement) := by
    intro x member
    obtain ⟨lit, inside, rfl⟩ := List.mem_map.mp member
    exact (complementIff value lit).mpr (fun h => satisfied ⟨lit, inside, h⟩)
  have full := (assignments_append value trail (candidate.map complement)).mpr
    ⟨rootSound value model, assumeNegation⟩
  have prepared := prepare_exact store trail (candidate.map complement) consistent value
  cases computed : prepare store (candidate.map complement) with
  | none => rw [computed] at prepared; exact prepared full
  | some result =>
    obtain ⟨final, appended⟩ := result
    rw [computed] at prepared
    have propagation : checkWatchedTrace formula (trail ++ appended) trace = true := by
      simpa [checkProbeRup, computed] using checked
    exact refutationSound value formula (trail ++ appended)
      (checkWatchedTrace_sound _ _ _ propagation) model (prepared.2.mpr full)

/-- Certify the assignments already installed before the temporary probe.
A root action names its reason clause in the stable Boolean database. -/
def deriveRoot [DecidableEq Var] (formula : Formula Var) (trail : Clause Var) :
    List (Nat × Literal Var) → Option (Clause Var)
  | [] => some trail
  | (index, lit) :: rest => do
    let reason ← formula[index]?
    if decide (lit ∈ reason) &&
      reason.all (fun other => decide (other = lit ∨ complement other ∈ trail))
    then deriveRoot formula (trail ++ [lit]) rest
    else none

theorem deriveRoot_sound [DecidableEq Var] (formula : Formula Var) (trail final : Clause Var)
    (steps : List (Nat × Literal Var))
    (checked : deriveRoot formula trail steps = some final)
    (value : Var → Bool) (model : modelsFormula value formula)
    (initial : modelsAssignments value trail) : modelsAssignments value final := by
  induction steps generalizing trail with
  | nil =>
    have same : trail = final := by simpa [deriveRoot] using checked
    exact same ▸ initial
  | cons step rest ih =>
    obtain ⟨index, lit⟩ := step
    cases selected : formula[index]? with
    | none => simp [deriveRoot, selected] at checked
    | some reason =>
      by_cases supports : lit ∈ reason ∧
          ∀ other ∈ reason, other = lit ∨ complement other ∈ trail
      · simp [deriveRoot, selected, Bool.and_eq_true, List.all_eq_true] at checked
        have remaining := checked.2
        have holdsLit : RupSoundness.holds value lit := by
          obtain ⟨witness, member, valid⟩ := model reason (List.mem_of_getElem? selected)
          rcases supports.2 witness member with eq | falseWitness
          · exact eq ▸ valid
          · exact False.elim ((complementIff value witness).mp (initial _ falseWitness) valid)
        apply ih _ remaining
        exact (assignments_append _ _ _).mpr ⟨initial, by simpa [modelsAssignments] using holdsLit⟩
      · simp [deriveRoot, selected, Bool.and_eq_true, List.all_eq_true, supports] at checked

/-- Independent replay of a RUP probe with an explicitly justified root.
Contradictions at the root can be checked with an empty candidate. -/
def checkRootedProbe [DecidableEq Var] (formula : Formula Var) (candidate : Clause Var)
    (roots : List (Nat × Literal Var)) (trace : Trace Var) : Bool :=
  match deriveRoot formula [] roots with
  | none => false
  | some trail =>
    match pushFresh (fun _ => none) trail with
    | none => false
    | some store => checkProbeRup formula store trail candidate trace

theorem checkRootedProbe_sound [DecidableEq Var] (formula : Formula Var) (candidate : Clause Var)
    (roots : List (Nat × Literal Var)) (trace : Trace Var)
    (checked : checkRootedProbe formula candidate roots trace = true) :
    ∀ value, modelsFormula value formula → modelsClause value candidate := by
  cases root : deriveRoot formula [] roots with
  | none => simp [checkRootedProbe, root] at checked
  | some trail =>
    cases store : pushFresh (fun _ => none) trail with
    | none => simp [checkRootedProbe, root, store] at checked
    | some current =>
      have consistent : Matches current trail := by
        simpa using pushFresh_matches (fun _ => none) current [] trail (by simp [Matches]) store
      exact checkProbeRup_sound formula current trail candidate trace consistent
        (fun value model => deriveRoot_sound formula [] trail roots root value model (by simp [modelsAssignments]))
        (by simpa [checkRootedProbe, root, store] using checked)

section RollbackExamples

private def extra : Literal Nat := ⟨1, false⟩
private def root : Queue Nat := ⟨set (fun _ => none) 0 (some true), [p], 1⟩

#guard match pushFresh root.store [extra] with
  | none => false
  | some extended =>
    let restored := rollback root.checkpoint ⟨extended, root.trail ++ [extra], 2⟩
    restored.store 0 == some true && restored.store 1 == none &&
      restored.trail == [p] && restored.qhead == 1

#guard (pushFresh root.store [np]).isNone
#guard (pushFresh root.store [extra, complement extra]).isNone

#guard (prepare root.store [p, extra, extra]).map Prod.snd == some [extra]
#guard (prepare root.store [p, np]).isNone
#guard checkRootedProbe [[p]] [p] [(0, p)] (.clash p)
#guard !checkRootedProbe [[p]] [np] [(0, p)] (.clash p)
#guard !checkRootedProbe [[p]] [p] [(0, np)] (.clash p)

end RollbackExamples

end SML.RupSoundness.Watched.Rollback
