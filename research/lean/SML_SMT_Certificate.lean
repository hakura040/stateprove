import SML_Linear_Proof_Checker
import SML_Rup_Soundness

namespace SML.SMTCertificate

open LinearProofChecker LinearProofChecker.Arithmetic RupSoundness

structure Atom (n : Nat) where
  coefficients : Fin n → Rat
  rhs : Rat
  comparison : Comparison

def Atom.holds (atom : Atom n) (value : Fin n → Rat) : Prop :=
  atom.comparison.holds (rationalDot (indices n) atom.coefficients value) atom.rhs

/-- Convert the designated sign of a comparison into an upper-bound row. -/
def Atom.row (atom : Atom n) (positive : Bool) : RationalRow n :=
  match positive, atom.comparison with
  | true, .le | false, .gt => ⟨atom.coefficients, atom.rhs, false⟩
  | true, .lt | false, .ge => ⟨atom.coefficients, atom.rhs, true⟩
  | true, .ge | false, .lt => ⟨fun i => -atom.coefficients i, -atom.rhs, false⟩
  | true, .gt | false, .le => ⟨fun i => -atom.coefficients i, -atom.rhs, true⟩

private theorem negDot (is : List (Fin n)) (c v : Fin n → Rat) :
    rationalDot is (fun i => -c i) v = -rationalDot is c v := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    change -c i * v i + rationalDot rest _ v = -(c i * v i + rationalDot rest c v)
    rw [ih, Rat.neg_mul]
    apply Rat.add_right_cancel (c i * v i + rationalDot rest c v)
    rw [Rat.neg_add_cancel, Rat.add_assoc,
      Rat.add_left_comm (-rationalDot rest c v), Rat.neg_add_cancel, Rat.add_zero,
      Rat.neg_add_cancel]

theorem atomRow_exact (atom : Atom n) (positive : Bool) (value : Fin n → Rat) :
    (atom.row positive).holds value ↔ signed positive (atom.holds value) := by
  have same : (atom.row positive).holds value ↔
      normalize positive atom.comparison (rationalDot (indices n) atom.coefficients value) atom.rhs := by
    obtain ⟨_, _, cmp⟩ := atom
    cases positive <;> cases cmp <;> simp [Atom.row, RationalRow.holds, normalize, negDot]
  exact same.trans (normalize_exact _ _ _ _)

def scaleAtom (atom : Atom n) (factor : Rat) : Atom n :=
  ⟨fun i => factor * atom.coefficients i, factor * atom.rhs,
    if factor < 0 then atom.comparison.reverse else atom.comparison⟩

theorem scaleAtom_exact (atom : Atom n) (factor : Rat) (value : Fin n → Rat)
    (nonzero : factor ≠ 0) : (scaleAtom atom factor).holds value ↔ atom.holds value := by
  unfold Atom.holds scaleAtom
  rw [rationalDot_scale]
  exact comparison_scale_exact _ _ _ _ nonzero

def canRoundAtom (atom : Atom n) (integers : Fin n → Bool) : Bool :=
  (indices n).all (fun i => decide (((atom.coefficients i).floor : Rat) = atom.coefficients i) &&
    decide (atom.coefficients i = 0 ∨ integers i = true))

def roundAtom (atom : Atom n) : Atom n :=
  let rounded := roundComparison atom.comparison atom.rhs
  ⟨atom.coefficients, (rounded.2 : Rat), rounded.1⟩

theorem roundAtom_exact (atom : Atom n) (integers : Fin n → Bool) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value) (checked : canRoundAtom atom integers = true) :
    (roundAtom atom).holds value ↔ atom.holds value := by
  simp only [canRoundAtom, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
  have dotEq := rationalDot_integral atom.coefficients value
    (fun i => (checked i (allIndices i)).1) (fun i nonzero => by
      obtain ⟨z, eq⟩ := respects i ((checked i (allIndices i)).2.resolve_left nonzero)
      simp [eq, Rat.floor_intCast])
  unfold Atom.holds roundAtom
  rw [dotEq]
  exact roundComparison_exact _ _ _

/-- Reference implementation of the scale and rounding part of smt.cjs
bound(). The factor is supplied by the producer, but zero is rejected
and rounding requires a checked integral support. -/
def normalizeBound (atom : Atom n) (integers : Fin n → Bool) (factor : Rat) : Option (Atom n) :=
  if factor = 0 then none else
    let scaled := scaleAtom atom factor
    some (if canRoundAtom scaled integers then roundAtom scaled else scaled)

theorem normalizeBound_exact (atom result : Atom n) (integers : Fin n → Bool)
    (factor : Rat) (value : Fin n → Rat) (respects : RespectsIntegrality integers value)
    (computed : normalizeBound atom integers factor = some result) :
    result.holds value ↔ atom.holds value := by
  by_cases zero : factor = 0
  · simp [normalizeBound, zero] at computed
  · by_cases round : canRoundAtom (scaleAtom atom factor) integers = true
    · have eq : roundAtom (scaleAtom atom factor) = result := by
        simpa [normalizeBound, zero, round] using computed
      rw [← eq, roundAtom_exact _ _ _ respects round, scaleAtom_exact _ _ _ zero]
    · have eq : scaleAtom atom factor = result := by
        simpa [normalizeBound, zero, round] using computed
      rw [← eq, scaleAtom_exact _ _ _ zero]

/-- Compile a numeric comparison by linearizing its difference, moving
the constant term to the bound and checking scale and integer rounding. -/
def compileComparison (op : Comparison) (left right : Linearization.Term n)
    (integers : Fin n → Bool) (factor : Rat) : Option (Atom n) := do
  let form ← Linearization.linearize (.sub left right)
  normalizeBound ⟨form.coefficient, -form.constant, op⟩ integers factor

theorem compileComparison_exact (op : Comparison) (left right : Linearization.Term n)
    (integers : Fin n → Bool) (factor : Rat) (result : Atom n) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (compiled : compileComparison op left right integers factor = some result) :
    result.holds value ↔ op.holds (left.eval value) (right.eval value) := by
  cases form : Linearization.linearize (.sub left right) with
  | none => simp [compileComparison, form] at compiled
  | some affine =>
    have normalized : normalizeBound ⟨affine.coefficient, -affine.constant, op⟩ integers factor = some result := by
      simpa [compileComparison, form] using compiled
    have evaluation := Linearization.linearize_sound (.sub left right) affine value form
    rw [normalizeBound_exact _ _ _ _ _ respects normalized]
    change op.holds (rationalDot (indices n) affine.coefficient value) (-affine.constant) ↔ _
    rw [← comparison_move_constant_exact, ← Linearization.Affine.eval, evaluation]
    exact comparison_sub_exact _ _ _

/-- Arithmetic equality is encoded by two independently normalized bounds. -/
def compileEquality (left right : Linearization.Term n) (integers : Fin n → Bool)
    (factor : Rat) : Option (Atom n × Atom n) := do
  let lower ← compileComparison .le left right integers factor
  let upper ← compileComparison .ge left right integers factor
  return (lower, upper)

theorem compileEquality_exact (left right : Linearization.Term n) (integers : Fin n → Bool)
    (factor : Rat) (bounds : Atom n × Atom n) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (compiled : compileEquality left right integers factor = some bounds) :
    (bounds.1.holds value ∧ bounds.2.holds value) ↔ left.eval value = right.eval value := by
  cases hle : compileComparison .le left right integers factor with
  | none => simp [compileEquality, hle] at compiled
  | some le =>
    cases hge : compileComparison .ge left right integers factor with
    | none => simp [compileEquality, hle, hge] at compiled
    | some ge =>
      have eq : (le, ge) = bounds := by simpa [compileEquality, hle, hge] using compiled
      rw [← eq]
      change (le.holds value ∧ ge.holds value) ↔ _
      rw [compileComparison_exact _ _ _ _ _ _ _ respects hle,
        compileComparison_exact _ _ _ _ _ _ _ respects hge]
      exact equality_as_bounds _ _

/-- The two implications emitted by smt.cjs iteVar. -/
def numericIteClauses (guard yes no : Literal Nat) : Formula Nat :=
  [[complement guard, yes], [guard, no]]

theorem numericIteClauses_exact (boolean : Nat → Bool) (guard yes no : Literal Nat)
    (output whenTrue whenFalse : Rat)
    (yesMeaning : RupSoundness.holds boolean yes ↔ output = whenTrue)
    (noMeaning : RupSoundness.holds boolean no ↔ output = whenFalse) :
    modelsFormula boolean (numericIteClauses guard yes no) ↔
      output = if BooleanCircuit.read boolean guard then whenTrue else whenFalse := by
  simp only [numericIteClauses, modelsFormula, List.mem_cons, List.not_mem_nil,
    or_false, or_imp, forall_and, forall_eq]
  have membership (a b : Literal Nat) :
      modelsClause boolean [a, b] ↔
        RupSoundness.holds boolean a ∨ RupSoundness.holds boolean b := by
    simp only [modelsClause, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨lit, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr rfl, h⟩
  rw [membership, membership, complementIff, yesMeaning, noMeaning, ← BooleanCircuit.read_true]
  cases BooleanCircuit.read boolean guard <;> simp

/-- Bind the emitted implications to the arithmetic bounds computed for
both branches and to the same numeric output coordinate. -/
theorem compiledNumericIte_exact (boolean : Nat → Bool) (guard yes no : Literal Nat)
    (output : Fin n) (whenTrue whenFalse : Linearization.Term n)
    (integers : Fin n → Bool) (trueFactor falseFactor : Rat)
    (trueBounds falseBounds : Atom n × Atom n) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (compiledTrue : compileEquality (.variable output) whenTrue integers trueFactor = some trueBounds)
    (compiledFalse : compileEquality (.variable output) whenFalse integers falseFactor = some falseBounds)
    (yesMeaning : RupSoundness.holds boolean yes ↔ trueBounds.1.holds value ∧ trueBounds.2.holds value)
    (noMeaning : RupSoundness.holds boolean no ↔ falseBounds.1.holds value ∧ falseBounds.2.holds value) :
    modelsFormula boolean (numericIteClauses guard yes no) ↔
      value output = if BooleanCircuit.read boolean guard then whenTrue.eval value else whenFalse.eval value :=
  numericIteClauses_exact boolean guard yes no _ _ _
    (yesMeaning.trans (compileEquality_exact _ _ _ _ _ _ respects compiledTrue))
    (noMeaning.trans (compileEquality_exact _ _ _ _ _ _ respects compiledFalse))

namespace NumericIte

open Linearization

def dependencies : Term n → List (Fin n)
  | .numeral _ => []
  | .variable i => [i]
  | .toReal arg | .neg arg => dependencies arg
  | .add left right | .sub left right | .mul left right | .div left right =>
    dependencies left ++ dependencies right

theorem eval_agrees (term : Term n) (v w : Fin n → Rat)
    (agrees : ∀ i ∈ dependencies term, v i = w i) : term.eval v = term.eval w := by
  induction term with
  | numeral _ => rfl
  | «variable» i => exact agrees i (by simp [dependencies])
  | toReal arg ih => exact ih agrees
  | neg arg ih => exact congrArg Neg.neg (ih agrees)
  | add l r ihL ihR | sub l r ihL ihR | mul l r ihL ihR | div l r ihL ihR =>
    have lEq := ihL (fun i h => agrees i (List.mem_append_left _ h))
    have rEq := ihR (fun i h => agrees i (List.mem_append_right _ h))
    simp only [Term.eval, lEq, rEq]

structure Definition (n : Nat) where
  output : Fin n
  guard : (Fin n → Rat) → Bool
  whenTrue : Term n
  whenFalse : Term n

def Definition.eval (definition : Definition n) (value : Fin n → Rat) : Rat :=
  if definition.guard value then definition.whenTrue.eval value else definition.whenFalse.eval value

/-- A condition may itself read arithmetic values, but only those already
defined when this output is allocated. -/
def Definition.ReadsBefore (definition : Definition n) : Prop :=
  (∀ v w, (∀ i : Fin n, i.val < definition.output.val → v i = w i) →
    definition.guard v = definition.guard w) ∧
  ∀ i ∈ dependencies definition.whenTrue ++ dependencies definition.whenFalse,
    i.val < definition.output.val

theorem eval_before (definition : Definition n) (reads : definition.ReadsBefore)
    (v w : Fin n → Rat)
    (agrees : ∀ i : Fin n, i.val < definition.output.val → v i = w i) :
    definition.eval v = definition.eval w := by
  unfold Definition.eval
  rw [reads.1 v w agrees,
    eval_agrees definition.whenTrue v w (fun i h => agrees i (reads.2 i (List.mem_append_left _ h))),
    eval_agrees definition.whenFalse v w (fun i h => agrees i (reads.2 i (List.mem_append_right _ h)))]

def Ordered (next : Nat) : List (Definition n) → Prop
  | [] => True
  | definition :: rest =>
    definition.output.val = next ∧ definition.ReadsBefore ∧ Ordered (next + 1) rest

def assign (definition : Definition n) (value : Fin n → Rat) : Fin n → Rat :=
  fun i => if i = definition.output then definition.eval value else value i

def evaluate (value : Fin n → Rat) : List (Definition n) → Fin n → Rat
  | [] => value
  | definition :: rest => evaluate (assign definition value) rest

theorem preserves_prefix (next : Nat) (definitions : List (Definition n))
    (ordered : Ordered next definitions) (value : Fin n → Rat)
    (i : Fin n) (earlier : i.val < next) :
    evaluate value definitions i = value i := by
  induction definitions generalizing next value with
  | nil => rfl
  | cons definition rest ih =>
    obtain ⟨index, _, tail⟩ := ordered
    rw [evaluate, ih (next + 1) tail _ (by omega)]
    have different : i ≠ definition.output := by
      intro eq
      have := congrArg Fin.val eq
      omega
    simp [assign, different]

def Satisfies (value : Fin n → Rat) (definitions : List (Definition n)) : Prop :=
  ∀ definition ∈ definitions, value definition.output = definition.eval value

/-- Fresh, dependency-ordered assignments preserve the input prefix and
simultaneously satisfy every numeric ITE definition. -/
theorem evaluate_satisfies (next : Nat) (definitions : List (Definition n))
    (ordered : Ordered next definitions) (value : Fin n → Rat) :
    Satisfies (evaluate value definitions) definitions := by
  induction definitions generalizing next value with
  | nil => simp [Satisfies]
  | cons definition rest ih =>
    obtain ⟨index, reads, tail⟩ := ordered
    intro chosen member
    rw [evaluate]
    rcases List.mem_cons.mp member with eq | later
    · subst chosen
      have finalAgree (i : Fin n) (bound : i.val < next + 1) :
          evaluate (assign definition value) rest i = assign definition value i :=
        preserves_prefix _ rest tail _ i bound
      have earlier (i : Fin n) (bound : i.val < definition.output.val) :
          evaluate (assign definition value) rest i = value i := by
        have ne : i ≠ definition.output := by
          intro eq
          have := congrArg Fin.val eq
          omega
        rw [finalAgree i (by omega)]
        simp [assign, ne]
      rw [finalAgree definition.output (by omega), eval_before definition reads _ _ earlier]
      simp [assign]
    · exact ih (next + 1) tail _ chosen later

/-- A model agreeing with the original inputs cannot choose different
values for the auxiliary coordinates allocated by an ordered list. -/
theorem evaluate_unique (next : Nat) (definitions : List (Definition n))
    (ordered : Ordered next definitions) (input model : Fin n → Rat)
    (agrees : ∀ i : Fin n, i.val < next → model i = input i)
    (valid : Satisfies model definitions) (i : Fin n) (allocated : i.val < next + definitions.length) :
    model i = evaluate input definitions i := by
  induction definitions generalizing next input with
  | nil => exact agrees i (by simpa using allocated)
  | cons definition rest ih =>
    obtain ⟨index, reads, tail⟩ := ordered
    rw [evaluate]
    apply ih (next + 1) tail _ _ (fun d hd => valid d (List.mem_cons_of_mem _ hd))
      (by simp at allocated ⊢; omega)
    intro j earlier
    by_cases eq : j = definition.output
    · subst j
      rw [valid definition (by simp), assign, if_pos rfl]
      exact eval_before definition reads _ _ (fun k hk => agrees k (by omega))
    · rw [assign, if_neg eq]
      have different : j.val ≠ definition.output.val := fun h => eq (Fin.ext h)
      exact agrees j (by omega)

/-- Integer terms in this fragment exclude real coercion and division. -/
inductive IntegralTerm (integers : Fin n → Bool) : Term n → Prop where
  | numeral (z : Int) : IntegralTerm integers (.numeral (z : Rat))
  | variable (i : Fin n) : integers i = true → IntegralTerm integers (.variable i)
  | neg : IntegralTerm integers t → IntegralTerm integers (.neg t)
  | add : IntegralTerm integers l → IntegralTerm integers r → IntegralTerm integers (.add l r)
  | sub : IntegralTerm integers l → IntegralTerm integers r → IntegralTerm integers (.sub l r)
  | mul : IntegralTerm integers l → IntegralTerm integers r → IntegralTerm integers (.mul l r)

theorem eval_integral (integers : Fin n → Bool) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value) {t : Term n}
    (typed : IntegralTerm integers t) : ∃ z : Int, t.eval value = (z : Rat) := by
  induction typed with
  | numeral z => exact ⟨z, rfl⟩
  | «variable» i marked => exact respects i marked
  | neg _ ih =>
    obtain ⟨z, h⟩ := ih
    exact ⟨-z, by simp [Term.eval, h, Rat.intCast_neg]⟩
  | add _ _ ihL ihR =>
    obtain ⟨a, ha⟩ := ihL
    obtain ⟨b, hb⟩ := ihR
    exact ⟨a + b, by simp [Term.eval, ha, hb, Rat.intCast_add]⟩
  | sub _ _ ihL ihR =>
    obtain ⟨a, ha⟩ := ihL
    obtain ⟨b, hb⟩ := ihR
    exact ⟨a - b, by simp [Term.eval, ha, hb, Rat.intCast_sub]⟩
  | mul _ _ ihL ihR =>
    obtain ⟨a, ha⟩ := ihL
    obtain ⟨b, hb⟩ := ihR
    exact ⟨a * b, by simp [Term.eval, ha, hb, Rat.intCast_mul]⟩

theorem evaluate_preserves_integrality (integers : Fin n → Bool)
    (definitions : List (Definition n)) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (typed : ∀ d ∈ definitions, integers d.output = true →
      IntegralTerm integers d.whenTrue ∧ IntegralTerm integers d.whenFalse) :
    RespectsIntegrality integers (evaluate value definitions) := by
  induction definitions generalizing value with
  | nil => exact respects
  | cons definition rest ih =>
    rw [evaluate]
    apply ih _ _ (fun d hd => typed d (List.mem_cons_of_mem _ hd))
    intro i marked
    by_cases h : i = definition.output
    · subst i
      obtain ⟨yes, no⟩ := typed definition (by simp) marked
      rw [assign, if_pos rfl, Definition.eval]
      split
      · exact eval_integral integers value respects yes
      · exact eval_integral integers value respects no
    · simpa [assign, h] using respects i marked

end NumericIte

def Interprets (atoms : Nat → Option (Atom n)) (boolean : Nat → Bool)
    (value : Fin n → Rat) : Prop :=
  ∀ id atom, atoms id = some atom → (boolean id = true ↔ atom.holds value)

/-- For a theory clause, take the arithmetic rows for its negated
literals. A proposition without an arithmetic atom cannot use this rule. -/
def theoryRows (atoms : Nat → Option (Atom n)) : Clause Nat → Option (List (RationalRow n))
  | [] => some []
  | lit :: rest => do
    let atom ← atoms lit.var
    let tail ← theoryRows atoms rest
    return atom.row (!lit.positive) :: tail

theorem theoryRows_hold (atoms : Nat → Option (Atom n)) (boolean : Nat → Bool)
    (value : Fin n → Rat) (agrees : Interprets atoms boolean value)
    (clause : Clause Nat) (rows : List (RationalRow n))
    (computed : theoryRows atoms clause = some rows)
    (allFalse : ∀ lit ∈ clause, ¬ RupSoundness.holds boolean lit) :
    ∀ row ∈ rows, row.holds value := by
  induction clause generalizing rows with
  | nil =>
    simp [theoryRows] at computed
    subst rows
    simp
  | cons lit rest ih =>
    cases found : atoms lit.var with
    | none => simp [theoryRows, found] at computed
    | some atom =>
      cases tail : theoryRows atoms rest with
      | none => simp [theoryRows, found, tail] at computed
      | some tailRows =>
        have equation : atom.row (!lit.positive) :: tailRows = rows := by
          simpa [theoryRows, found, tail] using computed
        subst rows
        intro row member
        rcases List.mem_cons.mp member with rfl | later
        · apply (atomRow_exact _ _ _).mpr
          have denied := allFalse lit (by simp)
          obtain ⟨id, positive⟩ := lit
          cases positive
          · have bit : boolean id = true := by
              cases actual : boolean id <;> simp [RupSoundness.holds, actual] at denied ⊢
            exact (agrees id atom found).mp bit
          · exact fun trueAtom => denied ((agrees id atom found).mpr trueAtom)
        · exact ih tailRows tail (fun lit hm => allFalse lit (List.mem_cons_of_mem _ hm)) _ later

def checkTheory (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (clause : Clause Nat) (proof : Elimination n) : Bool :=
  match theoryRows atoms clause with
  | none => false
  | some rows => checkMixedUnsat rows integers proof

theorem checkTheory_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (boolean : Nat → Bool) (value : Fin n → Rat)
    (agrees : Interprets atoms boolean value) (respects : RespectsIntegrality integers value)
    (clause : Clause Nat) (proof : Elimination n)
    (checked : checkTheory atoms integers clause proof = true) :
    modelsClause boolean clause := by
  classical
  by_cases modeled : modelsClause boolean clause
  · exact modeled
  exfalso
  have allFalse : ∀ lit ∈ clause, ¬ RupSoundness.holds boolean lit :=
    fun lit member holdsLit => modeled ⟨lit, member, holdsLit⟩
  cases computed : theoryRows atoms clause with
  | none => simp [checkTheory, computed] at checked
  | some rows =>
    exact checkMixedUnsat_sound rows integers proof (by simpa [checkTheory, computed] using checked)
      ⟨value, respects, theoryRows_hold atoms boolean value agrees clause rows computed allFalse⟩

def checkIndexedTheory (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (clause : Clause Nat) (steps : List (IndexedStep n)) (conclusion : Nat) : Bool :=
  match theoryRows atoms clause with
  | none => false
  | some rows => checkIndexedUnsat rows integers steps conclusion

theorem checkIndexedTheory_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (boolean : Nat → Bool) (value : Fin n → Rat)
    (agrees : Interprets atoms boolean value) (respects : RespectsIntegrality integers value)
    (clause : Clause Nat) (steps : List (IndexedStep n)) (conclusion : Nat)
    (checked : checkIndexedTheory atoms integers clause steps conclusion = true) :
    modelsClause boolean clause := by
  classical
  by_cases modeled : modelsClause boolean clause
  · exact modeled
  exfalso
  have allFalse : ∀ lit ∈ clause, ¬ RupSoundness.holds boolean lit :=
    fun lit member holdsLit => modeled ⟨lit, member, holdsLit⟩
  cases computed : theoryRows atoms clause with
  | none => simp [checkIndexedTheory, computed] at checked
  | some rows =>
    exact checkIndexedUnsat_sound rows integers steps conclusion
      (by simpa [checkIndexedTheory, computed] using checked)
      ⟨value, respects, theoryRows_hold atoms boolean value agrees clause rows computed allFalse⟩

def checkTheoryFrom (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (arithmetic : List (Clause Nat × Elimination n)) (clause : Clause Nat) : Bool :=
  arithmetic.any (fun (candidate, proof) =>
    decide (candidate = clause) && checkTheory atoms integers candidate proof)

theorem checkTheoryFrom_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (arithmetic : List (Clause Nat × Elimination n)) (boolean : Nat → Bool)
    (value : Fin n → Rat) (agrees : Interprets atoms boolean value)
    (respects : RespectsIntegrality integers value) (clause : Clause Nat)
    (checked : checkTheoryFrom atoms integers arithmetic clause = true) :
    modelsClause boolean clause := by
  simp only [checkTheoryFrom, List.any_eq_true] at checked
  obtain ⟨⟨candidate, proof⟩, _, valid⟩ := checked
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  rw [← valid.1]
  exact checkTheory_sound atoms integers boolean value agrees respects candidate proof valid.2

def checkSMTUnsat (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (base : Formula Nat) (assumptions : Clause Nat)
    (arithmetic : List (Clause Nat × Elimination n)) (steps : List (MixedStep Nat))
    (closing : Step Nat) : Bool :=
  match checkMixed (checkTheoryFrom atoms integers arithmetic) base steps with
  | none => false
  | some formula => checkUnsat formula assumptions [] closing

/-- The Boolean database and query assumptions are supplied separately.
Each inserted theory lemma is checked against the same atom table and
integer declarations used to interpret the Boolean model. -/
theorem checkSMTUnsat_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (base : Formula Nat) (assumptions : Clause Nat)
    (arithmetic : List (Clause Nat × Elimination n)) (steps : List (MixedStep Nat))
    (closing : Step Nat) (checked : checkSMTUnsat atoms integers base assumptions arithmetic steps closing = true) :
    ¬ ∃ (boolean : Nat → Bool) (value : Fin n → Rat), Interprets atoms boolean value ∧
      RespectsIntegrality integers value ∧ modelsFormula boolean base ∧ modelsAssignments boolean assumptions := by
  rintro ⟨boolean, value, agrees, respects, valid, assumes⟩
  cases computed : checkMixed (checkTheoryFrom atoms integers arithmetic) base steps with
  | none => simp [checkSMTUnsat, computed] at checked
  | some formula =>
    have finalValid := checkMixedSound _ boolean
      (fun clause ok => checkTheoryFrom_sound atoms integers arithmetic boolean value agrees respects clause ok)
      base formula steps valid computed
    exact checkUnsatSound formula assumptions [] closing (by simpa [checkSMTUnsat, computed] using checked)
      ⟨boolean, finalValid, assumes⟩

/-- Clause IDs are chronological. Duplicate literals are removed in
first-occurrence order, matching the watched database's insertion. -/
private def distinctFrom (seen : Clause Nat) : Clause Nat → Clause Nat
  | [] => []
  | lit :: rest => if lit ∈ seen then distinctFrom seen rest
    else lit :: distinctFrom (lit :: seen) rest

private theorem mem_distinctFrom (seen clause : Clause Nat) (lit : Literal Nat) :
    lit ∈ distinctFrom seen clause ↔ lit ∈ clause ∧ lit ∉ seen := by
  induction clause generalizing seen with
  | nil => simp [distinctFrom]
  | cons head rest ih =>
    by_cases used : head ∈ seen
    · by_cases equal : lit = head
      · subst lit
        simp [distinctFrom, used, ih]
      · simp [distinctFrom, used, ih, equal]
    · by_cases equal : lit = head
      · subst lit
        simp [distinctFrom, used]
      · simp [distinctFrom, used, ih, equal]

private def appendClause (database : Formula Nat) (clause : Clause Nat) : Formula Nat :=
  database ++ [distinctFrom [] clause]

private theorem appendClause_models (boolean : Nat → Bool) (database : Formula Nat)
    (clause : Clause Nat) (db : modelsFormula boolean database) (holdsClause : modelsClause boolean clause) :
    modelsFormula boolean (appendClause database clause) := by
  intro added h
  rcases List.mem_append.mp h with previous | appended
  · exact db added previous
  · have eq : added = distinctFrom [] clause := by simpa using appended
    subst added
    obtain ⟨lit, member, truth⟩ := holdsClause
    exact ⟨lit, (mem_distinctFrom [] clause lit).mpr ⟨member, by simp⟩, truth⟩

structure LoggedRup where
  candidate : Clause Nat
  roots : List (Nat × Literal Nat)
  trace : Watched.Trace Nat

def LoggedRup.check (proof : LoggedRup) (database : Formula Nat) : Bool :=
  Watched.Rollback.checkRootedProbe database proof.candidate proof.roots proof.trace

inductive LogEntry (n : Nat)
  | input (clause : Clause Nat)
  | theory (clause : Clause Nat) (steps : List (IndexedStep n)) (conclusion : Nat)
  | learned (proof : LoggedRup)

def inputClauses (entries : List (LogEntry n)) : Formula Nat :=
  entries.filterMap fun
    | .input clause => some clause
    | _ => none

/-- Input clauses are bound to the caller's database by the outer
checker. Each other entry must be justified before it is added. -/
def replayLog (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (database : Formula Nat) : List (LogEntry n) → Option (Formula Nat)
  | [] => some database
  | .input clause :: rest => replayLog atoms integers (appendClause database clause) rest
  | .theory clause steps conclusion :: rest =>
    if checkIndexedTheory atoms integers clause steps conclusion then
      replayLog atoms integers (appendClause database clause) rest
    else none
  | .learned proof :: rest =>
    if proof.check database then
      replayLog atoms integers (appendClause database proof.candidate) rest
    else none

theorem replayLog_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (value : Fin n → Rat) (boolean : Nat → Bool)
    (agrees : Interprets atoms boolean value) (respects : RespectsIntegrality integers value)
    (entries : List (LogEntry n)) (database result : Formula Nat)
    (validInputs : modelsFormula boolean (inputClauses entries))
    (validDB : modelsFormula boolean database)
    (replayed : replayLog atoms integers database entries = some result) :
    modelsFormula boolean result := by
  induction entries generalizing database with
  | nil =>
    have eq : database = result := by simpa [replayLog] using replayed
    exact eq ▸ validDB
  | cons entry rest ih =>
    cases entry with
    | input clause =>
      apply ih _ (fun c mem => validInputs c (List.mem_cons_of_mem clause mem))
        (appendClause_models _ _ _ validDB (validInputs clause (by simp [inputClauses])))
      exact replayed
    | theory clause steps conclusion =>
      by_cases valid : checkIndexedTheory atoms integers clause steps conclusion = true
      · apply ih _ validInputs (appendClause_models _ _ _ validDB
          (checkIndexedTheory_sound atoms integers boolean value agrees respects clause steps conclusion valid))
        simpa [replayLog, valid] using replayed
      · simp [replayLog, valid] at replayed
    | learned proof =>
      by_cases valid : proof.check database = true
      · apply ih _ validInputs (appendClause_models _ _ _ validDB
          (Watched.Rollback.checkRootedProbe_sound _ _ _ _ valid boolean validDB))
        simpa [replayLog, valid] using replayed
      · simp [replayLog, valid] at replayed

/-- Check one selected final entry with external input clauses and query
assumptions. Earlier finals need not be replayed: they add no clauses. -/
def checkChronologicalUnsat (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (trustedInputs : Formula Nat) (assumptions : Clause Nat) (entries : List (LogEntry n))
    (closing : LoggedRup) : Bool :=
  decide (inputClauses entries = trustedInputs) &&
    closing.candidate.all (fun lit => decide (complement lit ∈ assumptions)) &&
    match replayLog atoms integers [] entries with
    | none => false
    | some database => closing.check database

theorem checkChronologicalUnsat_sound (atoms : Nat → Option (Atom n)) (integers : Fin n → Bool)
    (trustedInputs : Formula Nat) (assumptions : Clause Nat) (entries : List (LogEntry n))
    (closing : LoggedRup)
    (checked : checkChronologicalUnsat atoms integers trustedInputs assumptions entries closing = true) :
    ¬ ∃ (boolean : Nat → Bool) (value : Fin n → Rat), Interprets atoms boolean value ∧
      RespectsIntegrality integers value ∧ modelsFormula boolean trustedInputs ∧ modelsAssignments boolean assumptions := by
  rintro ⟨boolean, value, agrees, respects, givenInputs, assumes⟩
  cases replayed : replayLog atoms integers [] entries with
  | none => simp [checkChronologicalUnsat, replayed] at checked
  | some database =>
    simp only [checkChronologicalUnsat, replayed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at checked
    have valid := replayLog_sound atoms integers value boolean agrees respects entries [] database
      (by simpa only [checked.1.1] using givenInputs) (by simp [modelsFormula]) replayed
    obtain ⟨lit, member, holdsLit⟩ :=
      Watched.Rollback.checkRootedProbe_sound _ _ _ _ checked.2 boolean valid
    exact (complementIff boolean lit).mp (assumes _ (checked.1.2 lit member)) holdsLit

/-- Evaluate an atom at a concrete arithmetic assignment. -/
def Atom.truth (atom : Atom n) (value : Fin n → Rat) : Bool :=
  let lhs := rationalDot (indices n) atom.coefficients value
  match atom.comparison with
  | .le => decide (lhs ≤ atom.rhs)
  | .lt => decide (lhs < atom.rhs)
  | .ge => decide (atom.rhs ≤ lhs)
  | .gt => decide (atom.rhs < lhs)

theorem atomTruth_exact (atom : Atom n) (value : Fin n → Rat) :
    atom.truth value = true ↔ atom.holds value := by
  obtain ⟨_, _, cmp⟩ := atom
  cases cmp <;> simp [Atom.truth, Atom.holds, Comparison.holds]

/-- Indexing the table by a Boolean variable gives its arithmetic atom,
if any. Empty or missing entries leave a free Boolean input. -/
def atomAt (atoms : List (Option (Atom n))) (id : Nat) : Option (Atom n) :=
  atoms[id]?.join

def withAtomInputs (atoms : List (Option (Atom n))) (free : Nat → Bool)
    (value : Fin n → Rat) (id : Nat) : Bool :=
  match atomAt atoms id with
  | none => free id
  | some atom => atom.truth value

theorem evaluation_interprets_atoms (atoms : List (Option (Atom n))) (next : Nat)
    (fits : atoms.length ≤ next) (gates : List BooleanCircuit.Gate)
    (free : Nat → Bool) (value : Fin n → Rat) :
    Interprets (atomAt atoms)
      (BooleanCircuit.evaluate next (withAtomInputs atoms free value) gates) value := by
  intro id atom found
  have inside : id < atoms.length := by
    by_cases h : id < atoms.length
    · exact h
    · have noneAt : atoms[id]? = none := List.getElem?_eq_none (by omega)
      simp [atomAt, noneAt] at found
  rw [BooleanCircuit.evaluate_preserves_inputs _ _ _ id (by omega)]
  simpa only [withAtomInputs, found] using atomTruth_exact atom value

/-- Only circuit-generated clauses and the signed root enter the checker.
Atom variables must fit in the input prefix reserved before any gate
allocates its fresh identifier. -/
def checkCircuitSMTUnsat (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List BooleanCircuit.Gate) (root : Literal Nat)
    (arithmetic : List (Clause Nat × Elimination n)) (steps : List (MixedStep Nat))
    (closing : Step Nat) : Bool :=
  decide (atoms.length ≤ next) && BooleanCircuit.checkOrder next gates &&
    decide (root.var < next + gates.length) &&
    checkSMTUnsat (atomAt atoms) integers (BooleanCircuit.encode next gates)
      [root] arithmetic steps closing

/-- A checked certificate excludes every satisfying evaluation of the
Boolean circuit at an arithmetic assignment respecting the integer sorts. -/
theorem checkCircuitSMTUnsat_sound (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List BooleanCircuit.Gate) (root : Literal Nat)
    (arithmetic : List (Clause Nat × Elimination n)) (steps : List (MixedStep Nat))
    (closing : Step Nat)
    (checked : checkCircuitSMTUnsat atoms integers next gates root arithmetic steps closing = true) :
    ∀ value free, RespectsIntegrality integers value →
      BooleanCircuit.read (BooleanCircuit.evaluate next (withAtomInputs atoms free value) gates) root = false := by
  simp only [checkCircuitSMTUnsat, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨fits, ordered⟩, _⟩, refuted⟩ := checked
  intro value free respects
  let boolean := BooleanCircuit.evaluate next (withAtomInputs atoms free value) gates
  change BooleanCircuit.read boolean root = false
  cases readRoot : BooleanCircuit.read boolean root with
  | false => rfl
  | true =>
    exfalso
    apply checkSMTUnsat_sound (atomAt atoms) integers (BooleanCircuit.encode next gates)
      [root] arithmetic steps closing refuted
    refine ⟨boolean, value, evaluation_interprets_atoms atoms next fits gates free value, respects, ?_, ?_⟩
    · exact BooleanCircuit.evaluate_models next _ gates ((BooleanCircuit.checkOrder_exact next gates).mp ordered)
    · intro lit member
      have equal : lit = root := by simpa using member
      subst lit
      exact (BooleanCircuit.read_true _ _).mp readRoot

namespace SourceBinding

open BooleanCircuit Linearization

/-- A source expression annotated with the Boolean identifiers claimed by
the producer. Nested negations reuse the same identifier with flipped sign. -/
inductive Expr (n : Nat)
  | input (id : Nat)
  | comparison (id : Nat) (op : Comparison) (left right : Term n) (factor : Rat)
  | constant (id : Nat) (value : Bool)
  | neg (arg : Expr n)
  | and (id : Nat) (left right : Expr n)
  | or (id : Nat) (left right : Expr n)
  | iff (id : Nat) (left right : Expr n)
  | ite (id : Nat) (condition yes no : Expr n)

def Expr.output : Expr n → Literal Nat
  | .input id | .comparison id _ _ _ _ | .and id _ _ | .or id _ _ | .iff id _ _ | .ite id _ _ _ =>
    ⟨id, true⟩
  | .constant id bit => ⟨id, bit⟩
  | .neg arg => complement arg.output

def Expr.meaning (value : Fin n → Rat) (free : Nat → Bool) : Expr n → Prop
  | .input id => free id = true
  | .comparison _ op left right _ => op.holds (left.eval value) (right.eval value)
  | .constant _ bit => bit = true
  | .neg arg => ¬ arg.meaning value free
  | .and _ left right => left.meaning value free ∧ right.meaning value free
  | .or _ left right => left.meaning value free ∨ right.meaning value free
  | .iff _ left right => left.meaning value free ↔ right.meaning value free
  | .ite _ condition yes no =>
    (condition.meaning value free ∧ yes.meaning value free) ∨
      (¬ condition.meaning value free ∧ no.meaning value free)

def Expr.truth (value : Fin n → Rat) (free : Nat → Bool) : Expr n → Bool
  | .input id => free id
  | .comparison _ op left right _ =>
    match op with
    | .le => decide (left.eval value ≤ right.eval value)
    | .lt => decide (left.eval value < right.eval value)
    | .ge => decide (right.eval value ≤ left.eval value)
    | .gt => decide (right.eval value < left.eval value)
  | .constant _ bit => bit
  | .neg arg => !(arg.truth value free)
  | .and _ left right => left.truth value free && right.truth value free
  | .or _ left right => left.truth value free || right.truth value free
  | .iff _ left right => left.truth value free == right.truth value free
  | .ite _ condition yes no =>
    if condition.truth value free then yes.truth value free else no.truth value free

theorem truth_exact (source : Expr n) (value : Fin n → Rat) (free : Nat → Bool) :
    source.truth value free = true ↔ source.meaning value free := by
  induction source with
  | input _ | constant _ _ => rfl
  | comparison _ op _ _ _ => cases op <;> simp [Expr.truth, Expr.meaning, Comparison.holds]
  | neg _ ih => simp [Expr.truth, Expr.meaning, ← ih]
  | and _ _ _ ihL ihR | or _ _ _ ihL ihR =>
    simp [Expr.truth, Expr.meaning, ihL, ihR]
  | iff _ l r ihL ihR =>
    cases hL : l.truth value free <;> cases hR : r.truth value free <;>
      simp_all [Expr.truth, Expr.meaning]
  | ite _ condition yes no ihC ihY ihN =>
    cases bit : condition.truth value free <;> simp_all [Expr.truth, Expr.meaning]

def Expr.numericDependencies : Expr n → List (Fin n)
  | .input _ | .constant _ _ => []
  | .comparison _ _ left right _ => NumericIte.dependencies left ++ NumericIte.dependencies right
  | .neg arg => arg.numericDependencies
  | .and _ left right | .or _ left right | .iff _ left right =>
    left.numericDependencies ++ right.numericDependencies
  | .ite _ condition yes no =>
    condition.numericDependencies ++ (yes.numericDependencies ++ no.numericDependencies)

theorem truth_agrees (source : Expr n) (v w : Fin n → Rat) (free : Nat → Bool)
    (agrees : ∀ i ∈ source.numericDependencies, v i = w i) :
    source.truth v free = source.truth w free := by
  induction source with
  | input _ | constant _ _ => rfl
  | comparison _ op left right _ =>
    have l := NumericIte.eval_agrees left v w (fun i h => agrees i (List.mem_append_left _ h))
    have r := NumericIte.eval_agrees right v w (fun i h => agrees i (List.mem_append_right _ h))
    cases op <;> simp [Expr.truth, l, r]
  | neg _ ih => rw [Expr.truth, Expr.truth, ih agrees]
  | and _ _ _ ihL ihR | or _ _ _ ihL ihR | iff _ _ _ ihL ihR =>
    rw [Expr.truth, Expr.truth, ihL (fun i h => agrees i (List.mem_append_left _ h)),
      ihR (fun i h => agrees i (List.mem_append_right _ h))]
  | ite _ _ _ _ ihC ihY ihN =>
    rw [Expr.truth, Expr.truth, ihC (fun i h => agrees i (List.mem_append_left _ h)),
      ihY (fun i h => agrees i (List.mem_append_right _ (List.mem_append_left _ h))),
      ihN (fun i h => agrees i (List.mem_append_right _ (List.mem_append_right _ h)))]

def compareAtoms (first second : Atom n) : Bool :=
  decide (first.comparison = second.comparison) && decide (first.rhs = second.rhs) &&
    (indices n).all (fun i => decide (first.coefficients i = second.coefficients i))

theorem compareAtoms_sound (first second : Atom n) (checked : compareAtoms first second = true) :
    first = second := by
  simp only [compareAtoms, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  have coeff : first.coefficients = second.coefficients :=
    funext fun i => checked.2 i (allIndices i)
  cases first
  cases second
  simp_all

def checkBinding (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) : Expr n → Bool
  | .input id => decide (id < next ∧ (atomAt atoms id).isNone)
  | .comparison id op left right factor =>
    match atomAt atoms id, compileComparison op left right integers factor with
    | some actual, some expected => compareAtoms actual expected
    | _, _ => false
  | .constant id _ => decide (gateAt next gates id = some .constantTrue)
  | .neg arg => checkBinding atoms integers next gates arg
  | .and id left right =>
    decide (gateAt next gates id = some (.all [left.output, right.output])) &&
      checkBinding atoms integers next gates left && checkBinding atoms integers next gates right
  | .or id left right =>
    decide (gateAt next gates id = some (.any [left.output, right.output])) &&
      checkBinding atoms integers next gates left && checkBinding atoms integers next gates right
  | .iff id left right =>
    decide (gateAt next gates id = some (.iff left.output right.output)) &&
      checkBinding atoms integers next gates left && checkBinding atoms integers next gates right
  | .ite id condition yes no =>
    decide (gateAt next gates id = some (.ite condition.output yes.output no.output)) &&
      checkBinding atoms integers next gates condition && checkBinding atoms integers next gates yes &&
      checkBinding atoms integers next gates no

theorem checkBinding_exact (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) (source : Expr n) (value : Fin n → Rat)
    (free boolean : Nat → Bool) (respects : RespectsIntegrality integers value)
    (interpreted : Interprets (atomAt atoms) boolean value)
    (matchesInput : ∀ id, id < next → atomAt atoms id = none → boolean id = free id)
    (model : modelsFormula boolean (encode next gates))
    (checked : checkBinding atoms integers next gates source = true) :
    RupSoundness.holds boolean source.output ↔ source.meaning value free := by
  have atGate (id : Nat) (gate : Gate) (found : gateAt next gates id = some gate) :
      boolean id = gate.eval boolean := encoded_gate_value next gates id gate boolean model found
  induction source with
  | input id =>
    simp only [checkBinding, decide_eq_true_eq] at checked
    have absent : atomAt atoms id = none := Option.isNone_iff_eq_none.mp checked.2
    simp [Expr.output, Expr.meaning, RupSoundness.holds, matchesInput id checked.1 absent]
  | comparison id op left right factor =>
    cases found : atomAt atoms id with
    | none => simp [checkBinding, found] at checked
    | some actual =>
      cases expected : compileComparison op left right integers factor with
      | none => simp [checkBinding, found, expected] at checked
      | some normalized =>
        have same := compareAtoms_sound actual normalized
          (by simpa [checkBinding, found, expected] using checked)
        change (boolean id = true) ↔ op.holds (left.eval value) (right.eval value)
        exact (interpreted id actual found).trans
          (same ▸ compileComparison_exact op left right integers factor normalized value respects expected)
  | constant id bit =>
    have trueGate : boolean id = true := atGate id .constantTrue (by simpa [checkBinding] using checked)
    cases bit <;> simp [Expr.output, Expr.meaning, RupSoundness.holds, trueGate]
  | neg arg ih =>
    simp only [Expr.output, Expr.meaning, complementIff]
    exact not_congr (ih checked)
  | and id left right ihL ihR =>
    simp only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] at checked
    change (boolean id = true) ↔ _
    rw [atGate _ _ checked.1.1]
    simp [Gate.eval, Expr.meaning, read_true, ihL checked.1.2, ihR checked.2]
  | or id left right ihL ihR =>
    simp only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] at checked
    change (boolean id = true) ↔ _
    rw [atGate _ _ checked.1.1]
    simp [Gate.eval, Expr.meaning, read_true, ihL checked.1.2, ihR checked.2]
  | iff id left right ihL ihR =>
    simp only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] at checked
    change (boolean id = true) ↔ _
    rw [atGate _ _ checked.1.1]
    have l := (read_true boolean left.output).trans (ihL checked.1.2)
    have r := (read_true boolean right.output).trans (ihR checked.2)
    cases hLeft : read boolean left.output <;> cases hRight : read boolean right.output <;>
      simp_all [Gate.eval, Expr.meaning]
  | ite id condition yes no ihC ihY ihN =>
    simp only [checkBinding, Bool.and_eq_true, decide_eq_true_eq] at checked
    change (boolean id = true) ↔ _
    rw [atGate _ _ checked.1.1.1]
    have c := (read_true boolean condition.output).trans (ihC checked.1.1.2)
    have y := (read_true boolean yes.output).trans (ihY checked.1.2)
    have n := (read_true boolean no.output).trans (ihN checked.2)
    cases hCond : read boolean condition.output <;> simp_all [Gate.eval, Expr.meaning]

/-- Bind the logged initial clauses to Lean's gate encoding. Only this
source expression's signed output is supplied as the query assumption. -/
def checkSourceUnsat (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) (source : Expr n) (entries : List (LogEntry n))
    (closing : LoggedRup) : Bool :=
  decide (atoms.length ≤ next) && checkOrder next gates &&
    checkBinding atoms integers next gates source &&
    checkChronologicalUnsat (atomAt atoms) integers (encode next gates)
      [source.output] entries closing

theorem checkSourceUnsat_sound (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) (source : Expr n) (entries : List (LogEntry n))
    (closing : LoggedRup)
    (checked : checkSourceUnsat atoms integers next gates source entries closing = true) :
    ∀ value free, RespectsIntegrality integers value → ¬ source.meaning value free := by
  simp only [checkSourceUnsat, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨fits, ordered⟩, boundToSource⟩, refuted⟩ := checked
  intro value free respects trueSource
  let boolean := evaluate next (withAtomInputs atoms free value) gates
  have model : modelsFormula boolean (encode next gates) :=
    evaluate_models next _ gates ((checkOrder_exact _ _).mp ordered)
  have interpreted := evaluation_interprets_atoms atoms next fits gates free value
  have inputs (id : Nat) (early : id < next) (absent : atomAt atoms id = none) :
      boolean id = free id := by
    change evaluate next (withAtomInputs atoms free value) gates id = free id
    rw [evaluate_preserves_inputs _ _ _ _ early]
    simp [withAtomInputs, absent]
  have root := (checkBinding_exact atoms integers next gates source value free boolean
    respects interpreted inputs model boundToSource).mpr trueSource
  apply checkChronologicalUnsat_sound _ _ _ _ _ _ refuted
  exact ⟨boolean, value, interpreted, respects, model, by simpa [modelsAssignments] using root⟩

structure EqualityWires where
  output : Nat
  upperBound : Nat
  lowerBound : Nat
  factor : Rat

def EqualityWires.expr (wires : EqualityWires) (left right : Term n) : Expr n :=
  .and wires.output
    (.comparison wires.upperBound .le left right wires.factor)
    (.comparison wires.lowerBound .ge left right wires.factor)

theorem equalityMeaning (w : EqualityWires) (left right : Term n)
    (value : Fin n → Rat) (free : Nat → Bool) :
    (w.expr left right).meaning value free ↔ left.eval value = right.eval value :=
  equality_as_bounds _ _

structure IteBinding (n : Nat) where
  output : Fin n
  condition : Expr n
  yes : Term n
  no : Term n
  yesWires : EqualityWires
  noWires : EqualityWires

def IteBinding.definition (ite : IteBinding n) (free : Nat → Bool) : NumericIte.Definition n :=
  ⟨ite.output, fun value => ite.condition.truth value free, ite.yes, ite.no⟩

def IteBinding.yesEquality (ite : IteBinding n) : Expr n :=
  ite.yesWires.expr (.variable ite.output) ite.yes

def IteBinding.noEquality (ite : IteBinding n) : Expr n :=
  ite.noWires.expr (.variable ite.output) ite.no

def IteBinding.clauses (ite : IteBinding n) : Formula Nat :=
  numericIteClauses ite.condition.output ite.yesEquality.output ite.noEquality.output

def IteBinding.dependencies (ite : IteBinding n) : List (Fin n) :=
  ite.condition.numericDependencies ++ (NumericIte.dependencies ite.yes ++ NumericIte.dependencies ite.no)

def checkNumericOrder (first : Nat) : List (IteBinding n) → Bool
  | [] => true
  | ite :: rest =>
    decide (ite.output.val = first) &&
      ite.dependencies.all (fun i => decide (i.val < first)) &&
      checkNumericOrder (first + 1) rest

theorem numericOrder_sound (first : Nat) (bindings : List (IteBinding n))
    (free : Nat → Bool) (checked : checkNumericOrder first bindings = true) :
    NumericIte.Ordered first (bindings.map (·.definition free)) := by
  induction bindings generalizing first with
  | nil => trivial
  | cons ite rest ih =>
    simp only [checkNumericOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
    obtain ⟨⟨position, earlier⟩, tail⟩ := checked
    change ite.output.val = first ∧ (ite.definition free).ReadsBefore ∧
      NumericIte.Ordered (first + 1) (rest.map (·.definition free))
    refine ⟨position, ⟨?_, ?_⟩, ih _ tail⟩
    · intro v w agrees
      exact truth_agrees ite.condition v w free
        (fun i h => agrees i (position ▸ earlier i (List.mem_append_left _ h)))
    · intro i member
      exact position ▸ earlier i (List.mem_append_right _ member)

def checkIntegerTerm (integers : Fin n → Bool) : Term n → Bool
  | .numeral c => decide ((c.floor : Rat) = c)
  | .variable i => integers i
  | .neg child => checkIntegerTerm integers child
  | .add l r | .sub l r | .mul l r => checkIntegerTerm integers l && checkIntegerTerm integers r
  | .toReal _ | .div _ _ => false

theorem integerTerm_sound (integers : Fin n → Bool) (term : Term n)
    (checked : checkIntegerTerm integers term = true) : NumericIte.IntegralTerm integers term := by
  induction term with
  | numeral c =>
    have integral : (c.floor : Rat) = c := by simpa [checkIntegerTerm] using checked
    exact integral ▸ NumericIte.IntegralTerm.numeral c.floor
  | «variable» i => exact .variable i checked
  | neg _ ih => exact .neg (ih checked)
  | add _ _ ihL ihR | sub _ _ ihL ihR | mul _ _ ihL ihR =>
    simp only [checkIntegerTerm, Bool.and_eq_true] at checked
    first
    | exact .add (ihL checked.1) (ihR checked.2)
    | exact .sub (ihL checked.1) (ihR checked.2)
    | exact .mul (ihL checked.1) (ihR checked.2)
  | toReal _ | div _ _ => contradiction

def checkIteBinding (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) (ite : IteBinding n) : Bool :=
  (!integers ite.output || (checkIntegerTerm integers ite.yes && checkIntegerTerm integers ite.no)) &&
    checkBinding atoms integers next gates ite.condition &&
    checkBinding atoms integers next gates ite.yesEquality &&
    checkBinding atoms integers next gates ite.noEquality

/-- A numeric conditional's implication clauses hold in the evaluated
model when every Boolean wire has been bound to its source meaning. -/
theorem iteClauses_model (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (next : Nat) (gates : List Gate) (ite : IteBinding n) (value : Fin n → Rat)
    (free boolean : Nat → Bool) (respects : RespectsIntegrality integers value)
    (interpreted : Interprets (atomAt atoms) boolean value)
    (inputs : ∀ id, id < next → atomAt atoms id = none → boolean id = free id)
    (model : modelsFormula boolean (encode next gates))
    (evaluated : value ite.output = (ite.definition free).eval value)
    (checked : checkIteBinding atoms integers next gates ite = true) :
    modelsFormula boolean ite.clauses := by
  simp only [checkIteBinding, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨_, conditionBound⟩, yesBound⟩, noBound⟩ := checked
  have meaning (e : Expr n) (valid : checkBinding atoms integers next gates e = true) :
      RupSoundness.holds boolean e.output ↔ e.meaning value free :=
    checkBinding_exact atoms integers next gates e value free boolean respects interpreted inputs model valid
  have guardMeaning : read boolean ite.condition.output = ite.condition.truth value free := by
    have iff := (read_true boolean ite.condition.output).trans
      ((meaning ite.condition conditionBound).trans (truth_exact _ _ _).symm)
    cases a : read boolean ite.condition.output <;> cases b : ite.condition.truth value free <;> simp_all
  apply (numericIteClauses_exact boolean ite.condition.output ite.yesEquality.output ite.noEquality.output
    (value ite.output) (ite.yes.eval value) (ite.no.eval value)
    ((meaning ite.yesEquality yesBound).trans (equalityMeaning _ _ _ _ _))
    ((meaning ite.noEquality noBound).trans (equalityMeaning _ _ _ _ _))).mpr
  rw [guardMeaning]
  exact evaluated

def numericInputClauses (next : Nat) (gates : List Gate) (bindings : List (IteBinding n)) : Formula Nat :=
  encode next gates ++ bindings.flatMap IteBinding.clauses

structure Query (n : Nat) where
  assertions : List (Expr n)
  assumptions : List (Expr n)

def Query.holds (query : Query n) (value : Fin n → Rat) (free : Nat → Bool) : Prop :=
  ∀ expr ∈ query.assertions ++ query.assumptions, expr.meaning value free

def queryInputClauses (next : Nat) (gates : List Gate) (bindings : List (IteBinding n))
    (query : Query n) : Formula Nat :=
  numericInputClauses next gates bindings ++ query.assertions.map (fun expr => [expr.output])

/-- Compare clause collections while allowing both order changes and
repeated copies of the same clause. The log still uses its original order. -/
def coveredBy (left right : Formula Nat) : Bool :=
  left.all (fun clause => right.any (fun expected => decide (clause.Perm expected)))

def sameClauses (left right : Formula Nat) : Bool :=
  coveredBy left right && coveredBy right left

theorem coveredBy_models (left right : Formula Nat) (boolean : Nat → Bool)
    (covered : coveredBy left right = true) (model : modelsFormula boolean right) :
    modelsFormula boolean left := by
  simp only [coveredBy, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at covered
  intro clause member
  obtain ⟨expected, known, perm⟩ := covered clause member
  obtain ⟨lit, member, truth⟩ := model expected known
  exact ⟨lit, perm.mem_iff.mpr member, truth⟩

theorem sameClauses_exact (left right : Formula Nat) (boolean : Nat → Bool)
    (checked : sameClauses left right = true) :
    modelsFormula boolean left ↔ modelsFormula boolean right := by
  simp only [sameClauses, Bool.and_eq_true] at checked
  exact ⟨coveredBy_models right left boolean checked.2, coveredBy_models left right boolean checked.1⟩

theorem sameClauses_self (formula : Formula Nat) : sameClauses formula formula = true := by
  have reflexive : coveredBy formula formula = true := by
    simp only [coveredBy, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact fun clause member => ⟨clause, member, List.Perm.refl clause⟩
  simp [sameClauses, reflexive]

/-- Bind asserted source formulas, source-level assumptions and input
clauses while independently checking the chronological proof indices. -/
def checkNumericQueryUnsat (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (first next : Nat) (gates : List Gate) (bindings : List (IteBinding n)) (query : Query n)
    (loggedInputs : Formula Nat) (entries : List (LogEntry n)) (closing : LoggedRup) : Bool :=
  decide (atoms.length ≤ next) && checkOrder next gates && checkNumericOrder first bindings &&
    bindings.all (checkIteBinding atoms integers next gates) &&
    (query.assertions ++ query.assumptions).all (checkBinding atoms integers next gates) &&
    sameClauses loggedInputs (queryInputClauses next gates bindings query) &&
    checkChronologicalUnsat (atomAt atoms) integers loggedInputs
      (query.assumptions.map Expr.output) entries closing

theorem checkNumericQueryUnsat_sound (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (first next : Nat) (gates : List Gate) (bindings : List (IteBinding n)) (query : Query n)
    (loggedInputs : Formula Nat) (entries : List (LogEntry n)) (closing : LoggedRup)
    (checked : checkNumericQueryUnsat atoms integers first next gates bindings query loggedInputs entries closing = true) :
    ∀ value free, RespectsIntegrality integers value →
      ¬ query.holds (NumericIte.evaluate value (bindings.map (·.definition free))) free := by
  simp only [checkNumericQueryUnsat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨fits, ordered⟩, orderNumeric⟩, validItes⟩, boundSources⟩, sameInputs⟩, refuted⟩ := checked
  intro input free originalSorts sourceTrue
  let defs := bindings.map (·.definition free)
  let value := NumericIte.evaluate input defs
  let boolean := evaluate next (withAtomInputs atoms free value) gates
  have typed : ∀ d ∈ defs, integers d.output = true →
      NumericIte.IntegralTerm integers d.whenTrue ∧ NumericIte.IntegralTerm integers d.whenFalse := by
    intro d member integral
    obtain ⟨binding, occurs, rfl⟩ := List.mem_map.mp member
    have valid := validItes binding occurs
    simp only [checkIteBinding, Bool.and_eq_true] at valid
    have branchTypes : checkIntegerTerm integers binding.yes = true ∧ checkIntegerTerm integers binding.no = true := by
      simpa [show integers binding.output = true from integral] using valid.1.1.1
    exact ⟨integerTerm_sound _ _ branchTypes.1, integerTerm_sound _ _ branchTypes.2⟩
  have respects : RespectsIntegrality integers value :=
    NumericIte.evaluate_preserves_integrality integers defs input originalSorts typed
  have evaluated : NumericIte.Satisfies value defs :=
    NumericIte.evaluate_satisfies first defs (numericOrder_sound first bindings free orderNumeric) input
  have model : modelsFormula boolean (encode next gates) :=
    evaluate_models next _ gates ((checkOrder_exact _ _).mp ordered)
  have interpreted := evaluation_interprets_atoms atoms next fits gates free value
  have inputs (id : Nat) (early : id < next) (absent : atomAt atoms id = none) :
      boolean id = free id := by
    change evaluate next (withAtomInputs atoms free value) gates id = free id
    rw [evaluate_preserves_inputs _ _ _ _ early]
    simp [withAtomInputs, absent]
  have allClauses : modelsFormula boolean (numericInputClauses next gates bindings) := by
    intro clause member
    rcases List.mem_append.mp member with ordinary | conditional
    · exact model clause ordinary
    · obtain ⟨binding, occurs, inClauses⟩ := List.mem_flatMap.mp conditional
      exact iteClauses_model atoms integers next gates binding value free boolean respects
        interpreted inputs model (evaluated _ (List.mem_map.mpr ⟨binding, occurs, rfl⟩))
        (validItes binding occurs) clause inClauses
  have root (expr : Expr n) (member : expr ∈ query.assertions ++ query.assumptions) :
      RupSoundness.holds boolean expr.output :=
    (checkBinding_exact atoms integers next gates expr value free boolean
      respects interpreted inputs model (boundSources expr member)).mpr (sourceTrue expr member)
  have canonical : modelsFormula boolean (queryInputClauses next gates bindings query) := by
    intro clause member
    rcases List.mem_append.mp member with auxiliary | sourceClause
    · exact allClauses clause auxiliary
    · obtain ⟨expr, asserted, rfl⟩ := List.mem_map.mp sourceClause
      exact ⟨expr.output, by simp, root expr (List.mem_append_left _ asserted)⟩
  have assumptions : modelsAssignments boolean (query.assumptions.map Expr.output) := by
    intro lit member
    obtain ⟨expr, assumed, rfl⟩ := List.mem_map.mp member
    exact root expr (List.mem_append_right _ assumed)
  apply checkChronologicalUnsat_sound _ _ _ _ _ _ refuted
  exact ⟨boolean, value, interpreted, respects, (sameClauses_exact _ _ _ sameInputs).mpr canonical, assumptions⟩

def checkNumericSourceUnsat (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (first next : Nat) (gates : List Gate) (bindings : List (IteBinding n)) (source : Expr n)
    (entries : List (LogEntry n)) (closing : LoggedRup) : Bool :=
  checkNumericQueryUnsat atoms integers first next gates bindings ⟨[], [source]⟩
    (numericInputClauses next gates bindings) entries closing

theorem checkNumericSourceUnsat_sound (atoms : List (Option (Atom n))) (integers : Fin n → Bool)
    (first next : Nat) (gates : List Gate) (bindings : List (IteBinding n)) (source : Expr n)
    (entries : List (LogEntry n)) (closing : LoggedRup)
    (checked : checkNumericSourceUnsat atoms integers first next gates bindings source entries closing = true) :
    ∀ value free, RespectsIntegrality integers value →
      ¬ source.meaning (NumericIte.evaluate value (bindings.map (·.definition free))) free := by
  intro value free respects trueSource
  apply checkNumericQueryUnsat_sound atoms integers first next gates bindings ⟨[], [source]⟩
    (numericInputClauses next gates bindings) entries closing checked value free respects
  intro expr member
  have eq : expr = source := by simpa using member
  exact eq.symm ▸ trueSource

end SourceBinding

end SML.SMTCertificate

namespace SML.SMTCertificate

open LinearProofChecker.Arithmetic RupSoundness

section IntegrationExample

/- The Boolean assumptions assert 2*x ≤ 1 and -2*x ≤ -1.
The theory lemma becomes derivable only when x is integral. -/
private def parityAtoms (id : Nat) : Option (Atom 1) :=
  match id with
  | 0 => some ⟨fun _ => 2, 1, .le⟩
  | 1 => some ⟨fun _ => -2, -1, .le⟩
  | _ => none

private def parityCertificate (integral : Bool) : Bool :=
  let upperLit : Literal Nat := ⟨0, true⟩
  let lowerLit : Literal Nat := ⟨1, true⟩
  let clause := [complement upperLit, complement lowerLit]
  let proof : Elimination 1 := .pair 0 (.round 1 2 (.input 0)) (.input 1)
  let closing : Step Nat :=
    ⟨clause, .conflict 0⟩
  checkSMTUnsat parityAtoms (fun _ => integral) [] [upperLit, lowerLit]
    [(clause, proof)] [.theory clause] closing

#guard parityCertificate true
#guard !parityCertificate false

private def circuitParityCertificate (integral : Bool) (next : Nat) : Bool :=
  let upperLit : Literal Nat := ⟨0, true⟩
  let lowerLit : Literal Nat := ⟨1, true⟩
  let root : Literal Nat := ⟨next, true⟩
  let clause := [complement upperLit, complement lowerLit]
  let proof : Elimination 1 := .pair 0 (.round 1 2 (.input 0)) (.input 1)
  let closing : Step Nat :=
    ⟨[complement root], .unit 1 upperLit (.unit 2 lowerLit (.conflict 0))⟩
  checkCircuitSMTUnsat [parityAtoms 0, parityAtoms 1] (fun _ => integral) next
    [.all [upperLit, lowerLit]] root [(clause, proof)] [.theory clause] closing

#guard circuitParityCertificate true 2
#guard !circuitParityCertificate false 2
#guard !circuitParityCertificate true 1

-- Scaling -2*x < -1 by -1/2 yields x > 1/2, and only the integer
-- version may strengthen that bound to x ≥ 1.
private def normalizedTruth (integral : Bool) (factor x : Rat) : Option Bool :=
  let atom : Atom 1 := ⟨fun _ => -2, -1, .lt⟩
  (normalizeBound atom (fun _ => integral) factor).map (fun result => result.truth (fun _ => x))

#guard normalizedTruth true ((-1 : Rat) / 2) 1 == some true
#guard normalizedTruth true ((-1 : Rat) / 2) 0 == some false
#guard normalizedTruth false ((-1 : Rat) / 2) ((3 : Rat) / 4) == some true
#guard normalizedTruth true 0 1 == none

private def x : Linearization.Term 1 := .variable 0

private def compiledTruth (value : Int) : Option Bool :=
  let left := Linearization.Term.div (.sub (.mul (.numeral 3) x) (.numeral 1)) (.numeral 2)
  (compileComparison .lt left (.numeral 4) (fun _ => true) 2).map
    (fun atom => atom.truth (fun _ => (value : Rat)))

#guard compiledTruth 2 == some true
#guard compiledTruth 3 == some false
#guard (Linearization.linearize (.mul x x)).isNone
#guard (Linearization.linearize (.div x x)).isNone
#guard (Linearization.linearize (.div x (.sub x x))).isNone

private def nestedIte (x : Rat) : Fin 3 → Rat :=
  NumericIte.evaluate (fun i => if i = 0 then x else 0)
    [⟨1, fun v => decide (0 < v 0), .add (.variable 0) (.numeral 1), .numeral 0⟩,
     ⟨2, fun v => decide (1 < v 1), .mul (.variable 1) (.numeral 2), .variable 1⟩]

#guard nestedIte 3 0 == 3
#guard nestedIte 3 2 == 8
#guard nestedIte (-1) 2 == 0

private def sourceParityCertificate (rightBound : Rat) : Bool :=
  let upperLit : Literal Nat := ⟨0, true⟩
  let lowerLit : Literal Nat := ⟨1, true⟩
  let root : Literal Nat := ⟨2, true⟩
  let clause := [complement upperLit, complement lowerLit]
  let gates : List BooleanCircuit.Gate := [.all [upperLit, lowerLit]]
  let source : SourceBinding.Expr 1 := .and 2
    (.comparison 0 .le (.mul (.numeral 2) x) (.numeral rightBound) 1)
    (.comparison 1 .le (.mul (.numeral (-2)) x) (.numeral (-1)) 1)
  let entries := (BooleanCircuit.encode 2 gates).map LogEntry.input ++
    [.theory clause [.round 1 2 0, .pair 0 2 1] 3]
  let closing : LoggedRup :=
    ⟨[complement root], [],
      .unit ⟨0, upperLit, complement root, []⟩
        (.unit ⟨1, lowerLit, complement root, []⟩ (.clauseConflict 3))⟩
  SourceBinding.checkSourceUnsat [parityAtoms 0, parityAtoms 1] (fun _ => true) 2 gates source entries closing

#guard sourceParityCertificate 1
#guard !sourceParityCertificate 2

private def numericIteQuery (yes : Linearization.Term 1) : Bool :=
  let guardLit : Literal Nat := ⟨0, true⟩
  let upperLit : Literal Nat := ⟨1, true⟩
  let lowerLit : Literal Nat := ⟨2, true⟩
  let root : Literal Nat := ⟨3, true⟩
  let eqLit : Literal Nat := ⟨4, true⟩
  let wires : SourceBinding.EqualityWires := ⟨4, 1, 2, 1⟩
  let bindings : List (SourceBinding.IteBinding 1) :=
    [⟨0, .input 0, yes, .numeral 0, wires, wires⟩]
  let atoms : List (Option (Atom 1)) :=
    [none, some ⟨fun _ => 1, 0, .le⟩, some ⟨fun _ => 1, 0, .ge⟩, some ⟨fun _ => 1, 1, .ge⟩]
  let gates : List BooleanCircuit.Gate := [.all [upperLit, lowerLit]]
  -- Keep the original equality implications in the supplied log.
  let input := BooleanCircuit.encode 4 gates ++ numericIteClauses guardLit eqLit eqLit
  let entries := input.map LogEntry.input ++
    [.theory [complement root, complement upperLit] [.pair 0 1 0] 2]
  let closing : LoggedRup :=
    ⟨[complement root], [],
      .unit ⟨5, complement upperLit, complement root, []⟩
        (.unit ⟨0, complement eqLit, upperLit, []⟩
          (.unit ⟨3, complement guardLit, eqLit, []⟩ (.clauseConflict 4)))⟩
  SourceBinding.checkNumericSourceUnsat atoms (fun _ => true) 0 4 gates bindings
    (.comparison 3 .gt x (.numeral 0) 1) entries closing

#guard numericIteQuery (.numeral 0)
#guard !numericIteQuery (.numeral 1)
#guard !numericIteQuery x

private def interleavedQuery (keepGateClause : Bool) (assumeNegative : Bool) : Bool :=
  let p : Literal Nat := ⟨0, true⟩
  let q : Literal Nat := ⟨1, true⟩
  let out : Literal Nat := ⟨2, true⟩
  let gates : List BooleanCircuit.Gate := [.all [p, q]]
  let claim : SourceBinding.Query 0 :=
    ⟨[.input 0, .and 2 (.input 0) (.input 1)], if assumeNegative then [.neg (.input 1)] else []⟩
  let logged := [[p], [out], [q, complement out], [complement out, p]] ++
    (if keepGateClause then [[out, complement p, complement q]] else [])
  let closing : LoggedRup := ⟨[q], [(0, p), (1, out), (2, q)], .clash q⟩
  SourceBinding.checkNumericQueryUnsat [] (fun _ => false) 0 2 gates [] claim
    logged (logged.map LogEntry.input) closing

#guard interleavedQuery true true
#guard !interleavedQuery false true
#guard !interleavedQuery true false

end IntegrationExample
end SML.SMTCertificate
