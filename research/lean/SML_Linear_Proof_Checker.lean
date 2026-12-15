import Std.Tactic
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Rat.Lemmas

namespace SML.LinearProofChecker

structure Row (n : Nat) where
  coefficient : Fin n → Int
  rhs : Int

def dot (indices : List (Fin n)) (coefficient value : Fin n → Int) : Int :=
  (indices.map fun i => coefficient i * value i).sum

def eval (row : Row n) (value : Fin n → Int) : Int :=
  dot (List.ofFn (fun i : Fin n => i)) row.coefficient value

def holds (row : Row n) (value : Fin n → Int) : Prop := eval row value ≤ row.rhs

def scale (weight : Int) (row : Row n) : Row n :=
  ⟨fun i => weight * row.coefficient i, weight * row.rhs⟩

def add (left right : Row n) : Row n :=
  ⟨fun i => left.coefficient i + right.coefficient i, left.rhs + right.rhs⟩

def divide (d : Int) (row : Row n) : Row n := ⟨fun i => row.coefficient i / d, row.rhs / d⟩

theorem dotScale (indices : List (Fin n)) (c v : Fin n → Int) (k : Int) :
    dot indices (fun i => k * c i) v = k * dot indices c v := by
  induction indices with
  | nil => simp [dot]
  | cons i rest ih =>
    change k * c i * v i + dot rest (fun i => k * c i) v =
      k * (c i * v i + dot rest c v)
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem dotAdd (indices : List (Fin n)) (u w v : Fin n → Int) :
    dot indices (fun i => u i + w i) v = dot indices u v + dot indices w v := by
  induction indices with
  | nil => simp [dot]
  | cons i rest ih =>
    change (u i + w i) * v i + dot rest (fun i => u i + w i) v =
      (u i * v i + dot rest u v) + (w i * v i + dot rest w v)
    rw [ih, Int.add_mul]
    omega

theorem dotZero (indices : List (Fin n)) (c v : Fin n → Int) (zero : ∀ i, c i = 0) :
    dot indices c v = 0 := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change c i * v i + dot rest c v = 0
    simp [zero i, ih]

theorem scaleSound (w : Int) (row : Row n) (value : Fin n → Int)
    (hw : 0 ≤ w) (valid : holds row value) : holds (scale w row) value := by
  unfold holds eval scale at *
  rw [dotScale]
  exact Int.mul_le_mul_of_nonneg_left valid hw

theorem addSound (left right : Row n) (value : Fin n → Int)
    (l : holds left value) (r : holds right value) : holds (add left right) value := by
  unfold holds eval add at *
  rw [dotAdd]
  change dot (List.ofFn id) left.coefficient value +
    dot (List.ofFn id) right.coefficient value ≤ left.rhs + right.rhs
  exact Int.add_le_add l r

theorem divideSound (d : Int) (row : Row n) (value : Fin n → Int)
    (positive : 0 < d) (divides : ∀ i, row.coefficient i % d = 0)
    (valid : holds row value) : holds (divide d row) value := by
  have restored : (fun i => d * (row.coefficient i / d)) = row.coefficient := by
    funext i
    have h := Int.mul_ediv_add_emod (row.coefficient i) d
    rw [divides, Int.add_zero] at h
    exact h
  unfold holds eval divide at *
  apply (Int.le_ediv_iff_mul_le positive).mpr
  rw [Int.mul_comm, ← dotScale, restored]
  exact valid

inductive Proof
  | input (index : Nat)
  | scale (weight : Int) (parent : Proof)
  | add (left right : Proof)
  | divide (positiveDivisor : Int) (parent : Proof)

def indices (n : Nat) : List (Fin n) := List.ofFn id

theorem allIndices (i : Fin n) : i ∈ indices n := List.mem_ofFn.mpr ⟨i, rfl⟩

def derive (base : List (Row n)) : Proof → Option (Row n)
  | .input i => base[i]?
  | .scale k node => if 0 ≤ k then (derive base node).map (scale k) else none
  | .add left right => do
      let l ← derive base left
      let r ← derive base right
      pure (add l r)
  | .divide d node => do
      let row ← derive base node
      if 0 < d && (indices n).all (fun i => decide (row.coefficient i % d = 0))
      then some (divide d row)
      else none

theorem deriveSound (base : List (Row n)) (value : Fin n → Int) (proof : Proof)
    (original : ∀ row ∈ base, holds row value) (row : Row n)
    (accepted : derive base proof = some row) : holds row value := by
  induction proof generalizing row with
  | input index => exact original _ (List.mem_of_getElem? accepted)
  | scale k parent ih =>
    by_cases positive : 0 ≤ k
    · cases sub : derive base parent with
      | none => simp [derive, positive, sub] at accepted
      | some prior =>
        simp [derive, positive, sub] at accepted
        subst row
        exact scaleSound k prior value positive (ih _ sub)
    · simp [derive, positive] at accepted
  | add left right leftIH rightIH =>
    cases l : derive base left with
    | none => simp [derive, l] at accepted
    | some a =>
      cases r : derive base right with
      | none => simp [derive, l, r] at accepted
      | some b =>
        simp [derive, l, r] at accepted
        subst row
        exact addSound a b value (leftIH _ l) (rightIH _ r)
  | divide d node ih =>
    cases h : derive base node with
    | none => simp [derive, h] at accepted
    | some before =>
      by_cases valid : 0 < d ∧ ∀ i, before.coefficient i % d = 0
      · simp [derive, h, List.all_eq_true, allIndices, valid.1, valid.2] at accepted
        subst row
        exact divideSound d before value valid.1 valid.2 (ih _ h)
      · simp [derive, h, List.all_eq_true, allIndices, valid] at accepted

def checkUnsat (base : List (Row n)) (proof : Proof) : Bool :=
  match derive base proof with
  | none => false
  | some row => decide (row.rhs < 0) &&
      (indices n).all (fun i => decide (row.coefficient i = 0))

theorem checkUnsatSound (base : List (Row n)) (proof : Proof)
    (checked : checkUnsat base proof = true) : ¬ ∃ value, ∀ row ∈ base, holds row value := by
  rintro ⟨value, prior⟩
  cases h : derive base proof with
  | none => simp [checkUnsat, h] at checked
  | some row =>
    have valid := deriveSound base value proof prior row h
    have signs : row.rhs < 0 ∧ ∀ i, row.coefficient i = 0 := by
      simpa [checkUnsat, h, List.all_eq_true, allIndices] using checked
    have zero := dotZero (indices n) row.coefficient value signs.2
    change dot (indices n) row.coefficient value ≤ row.rhs at valid
    omega

private def parityRows : List (Row 2) :=
  [⟨fun _ => 1, 1⟩, ⟨fun i => if i = 0 then 1 else -1, 0⟩,
   ⟨fun _ => -1, -1⟩, ⟨fun i => if i = 0 then -1 else 1, 0⟩]

example : checkUnsat parityRows
    (.add (.divide 2 (.add (.input 0) (.input 1))) (.divide 2 (.add (.input 2) (.input 3)))) = true := by decide
example : checkUnsat parityRows (.divide 2 (.input 0)) = false := by decide
example : checkUnsat parityRows (.scale (-1) (.input 0)) = false := by decide

/-- An equality consequence may use signed integer coefficients. The producer
can supply the row operations without the checker trusting its Hermite basis. -/
def equalityCombination (base : List (Row n)) :
    List (Nat × Int) → Option (Row n)
  | [] => some ⟨fun _ => 0, 0⟩
  | (index, weight) :: rest => do
    let row ← base[index]?
    let tail ← equalityCombination base rest
    pure (add (scale weight row) tail)

theorem equalityCombinationSound (base : List (Row n)) (value : Fin n → Int)
    (valid : ∀ row ∈ base, eval row value = row.rhs)
    (combination : List (Nat × Int)) (result : Row n)
    (certificate : equalityCombination base combination = some result) :
    eval result value = result.rhs := by
  induction combination generalizing result with
  | nil =>
    simp [equalityCombination] at certificate
    subst result
    exact dotZero _ _ _ (fun _ => rfl)
  | cons use rest ih =>
    obtain ⟨index, weight⟩ := use
    cases original : base[index]? with
    | none => simp [equalityCombination, original] at certificate
    | some row =>
      cases derived : equalityCombination base rest with
      | none => simp [equalityCombination, original, derived] at certificate
      | some tail =>
        simp [equalityCombination, original, derived] at certificate
        subst result
        have eqRow := valid row (List.mem_of_getElem? original)
        have eqTail := ih tail derived
        unfold eval at eqRow eqTail ⊢
        unfold add scale
        rw [dotAdd, dotScale, eqRow, eqTail]

theorem equalityDivisibilityUnsat (base : List (Row n))
    (combination : List (Nat × Int)) (row : Row n)
    (certificate : equalityCombination base combination = some row)
    (divisor : Int) (coefficients : ∀ i, divisor ∣ row.coefficient i)
    (obstruction : ¬ divisor ∣ row.rhs) :
    ¬ ∃ value, ∀ r ∈ base, eval r value = r.rhs := by
  rintro ⟨value, valid⟩
  have eq := equalityCombinationSound base value valid combination row certificate
  apply obstruction
  rw [← eq]
  unfold eval dot
  generalize List.ofFn (fun i : Fin n => i) = indices
  induction indices with
  | nil => exact Int.dvd_zero divisor
  | cons index tail ih =>
    exact Int.dvd_add (Int.dvd_trans (coefficients index) (Int.dvd_mul_right _ _)) ih

def checkEqualityConflict (base : List (Row n)) (combination : List (Nat × Int))
    (divisor : Int) : Bool :=
  match equalityCombination base combination with
  | none => false
  | some row => (indices n).all (fun i => decide (divisor ∣ row.coefficient i)) &&
      decide (¬ divisor ∣ row.rhs)

theorem checkEqualityConflictSound (base : List (Row n))
    (combination : List (Nat × Int)) (divisor : Int)
    (verified : checkEqualityConflict base combination divisor = true) :
    ¬ ∃ value, ∀ r ∈ base, eval r value = r.rhs := by
  cases combined : equalityCombination base combination with
  | none => simp [checkEqualityConflict, combined] at verified
  | some row =>
    simp only [checkEqualityConflict, combined, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at verified
    exact equalityDivisibilityUnsat base combination row combined divisor
      (fun i => verified.1 i (allIndices i)) verified.2

private def integerEqualities : List (Row 2) :=
  [⟨fun _ => 1, 1⟩, ⟨fun i => if i = 0 then 1 else -1, 0⟩]

example : ¬ ∃ value, ∀ r ∈ integerEqualities, eval r value = r.rhs := by
  apply equalityDivisibilityUnsat integerEqualities [(0, 1), (1, 1)]
    ⟨fun i => 1 + (if i = 0 then 1 else -1), 1⟩ (by simp [equalityCombination, integerEqualities, add, scale]) 2
  · intro i
    by_cases h : i = 0 <;> simp [h]
  · decide

example : checkEqualityConflict integerEqualities [(0, 1), (1, 1)] 2 = true := by decide
example : checkEqualityConflict integerEqualities [(0, 1), (1, 1)] 3 = false := by decide
example : checkEqualityConflict integerEqualities [(0, 1), (8, 1)] 2 = false := by decide


/-- Integer negation of a single non-strict inequality. -/
def Row.complement (row : Row n) : Row n :=
  ⟨fun i => -row.coefficient i, -row.rhs - 1⟩

theorem complementExact (r : Row n) (v : Fin n → Int) :
    holds r.complement v ↔ ¬ holds r v := by
  have eq : eval r.complement v = -eval r v := by
    simp only [eval, Row.complement]
    have scaled := dotScale (indices n) r.coefficient v (-1)
    simpa [indices, Int.neg_mul] using scaled
  unfold holds
  rw [eq]
  change -eval r v ≤ -r.rhs - 1 ↔ ¬ eval r v ≤ r.rhs
  omega

abbrev Formula (n : Nat) := List (Row n)

def satisfies (rows : Formula n) (value : Fin n → Int) : Prop :=
  ∀ r ∈ rows, holds r value

def evalFormula (rows : Formula n) (value : Fin n → Int) : Bool :=
  rows.all fun r => decide (eval r value ≤ r.rhs)

theorem evalFormulaExact (rows : Formula n) (value : Fin n → Int) :
    evalFormula rows value = true ↔ satisfies rows value := by
  simp [evalFormula, satisfies, holds, List.all_eq_true]

/-- Check an implication by refuting each possible violated conclusion. -/
def checkImplication (premises goals : Formula n) (proofs : List Proof) : Bool :=
  match goals, proofs with
  | [], [] => true
  | goal :: more, proof :: rest =>
    checkUnsat (goal.complement :: premises) proof && checkImplication premises more rest
  | _, _ => false

theorem implicationSound (premises goals : Formula n) (proofs : List Proof)
    (accepted : checkImplication premises goals proofs = true)
    (value : Fin n → Int) (prior : satisfies premises value) : satisfies goals value := by
  induction goals generalizing proofs with
  | nil => simp [satisfies]
  | cons goal more ih =>
    cases proofs with
    | nil => simp [checkImplication] at accepted
    | cons proof rest =>
      simp only [checkImplication, Bool.and_eq_true] at accepted
      intro row member
      rcases List.mem_cons.mp member with rfl | tail
      · apply Classical.byContradiction
        intro violated
        apply checkUnsatSound _ _ accepted.1
        exact ⟨value, fun r hr => (List.mem_cons.mp hr).elim
          (fun same => same.symm ▸ (complementExact row value).mpr violated)
          (fun h => prior r h)⟩
      · exact ih rest accepted.2 row tail

/-- Separate copies of a region are supplied for pre- and post-state in
the chosen variable layout. A rule can mention any number of inputs. -/
structure ClosureCase (n : Nat) where
  before : Formula n
  relation : Formula n
  after : Formula n
  proofs : List Proof

def ClosureCase.check (c : ClosureCase n) : Bool :=
  checkImplication (c.before ++ c.relation) c.after c.proofs

theorem ClosureCase.sound (c : ClosureCase n) (ok : c.check = true) (v : Fin n → Int)
    (before : satisfies c.before v) (edge : satisfies c.relation v) : satisfies c.after v := by
  exact implicationSound _ _ _ ok v
    (fun r hr => (List.mem_append.mp hr).elim (before r) (edge r))

inductive Reach (initial : State → Prop) (step : State → State → Prop) : State → Prop
  | seed : initial s → Reach initial step s
  | next : Reach initial step s → step s t → Reach initial step t

/-- The checked cases may use different control locations, guards and
input constraints. They must cover every concrete step out of the region. -/
theorem unreachableByClosure (initial exit region : State → Prop) (step : State → State → Prop)
    (cases : List (ClosureCase n)) (checked : cases.all ClosureCase.check = true)
    (entries : ∀ s, initial s → region s)
    (encode : ∀ s t, region s → step s t →
      ∃ c ∈ cases, ∃ v, satisfies c.before v ∧ satisfies c.relation v ∧
        (satisfies c.after v → region t))
    (excluded : ∀ s, region s → ¬ exit s) :
    ∀ s, Reach initial step s → ¬ exit s := by
  intro s path
  apply excluded
  induction path with
  | seed start => exact entries _ start
  | @next s t _ edge ih =>
    obtain ⟨c, member, v, before, relation, decode⟩ := encode s t ih edge
    exact decode (c.sound (List.all_eq_true.mp checked c member) v before relation)

/-- A concrete edge witness includes the operation input in its valuation.
Checking the constraints needs no search over alternate input values. -/
theorem witnessedStep (constraints : Formula n) (v : Fin n → Int)
    (step : State → State → Prop) (s t : State)
    (decode : satisfies constraints v → step s t)
    (accepted : evalFormula constraints v = true) : step s t :=
  decode ((evalFormulaExact constraints v).mp accepted)


def atRound (base stride : Fin n → Int) (round : Int) : Fin n → Int :=
  fun i => base i + round * stride i

private theorem dotSwap (is : List (Fin n)) (a b : Fin n → Int) :
    dot is a b = dot is b a := by
  unfold dot
  congr 1
  apply List.map_congr_left
  intro i _
  exact Int.mul_comm _ _

theorem evalAtRound (r : Row n) (base stride : Fin n → Int) (round : Int) :
    eval r (atRound base stride round) = eval r base + round * eval r stride := by
  unfold eval
  rw [dotSwap _ r.coefficient (atRound base stride round)]
  change dot _ (fun i => base i + round * stride i) r.coefficient = _
  rw [dotAdd _ base (fun i => round * stride i), dotScale _ stride,
    dotSwap _ base r.coefficient, dotSwap _ stride r.coefficient]

def checkRounds (rows : Formula n) (base stride : Fin n → Int) (last : Nat) : Bool :=
  evalFormula rows base && evalFormula rows (atRound base stride last)

/-- A conjunction of linear integer inequalities stays true along a
fixed progression exactly when the first and last points satisfy it. -/
theorem checkRoundsExact (rows : Formula n) (base stride : Fin n → Int) (last : Nat) :
    checkRounds rows base stride last = true ↔
      ∀ k : Nat, k ≤ last → satisfies rows (atRound base stride k) := by
  simp only [checkRounds, Bool.and_eq_true, evalFormulaExact]
  constructor
  · rintro ⟨first, final⟩ k bound row member
    have lo := first row member
    have hi := final row member
    unfold holds at lo hi ⊢
    rw [evalAtRound] at hi ⊢
    by_cases nonneg : 0 ≤ eval row stride
    · have le := Int.mul_le_mul_of_nonneg_right (a := (k : Int)) (b := (last : Int))
        (by omega) nonneg
      omega
    · have le := Int.mul_nonpos_of_nonneg_of_nonpos (a := (k : Int)) (b := eval row stride)
        (by omega) (by omega)
      omega
  · intro each
    have zero : atRound base stride (0 : Nat) = base := by funext i; simp [atRound]
    exact ⟨zero ▸ each 0 (Nat.zero_le _), each last (Nat.le_refl _)⟩

inductive BlockRun (step : State → Input → State → Prop) :
    State → List Input → State → Prop
  | done : BlockRun step s [] s
  | push : step s a t → BlockRun step t as u → BlockRun step s (a :: as) u

/-- A block can encode internal guards, prefixes, and a fresh input at
each round. The decoder is the obligation relating these rows to the
concrete operation block. The certificate is independent of round count. -/
theorem repeatWithInputs (rows : Formula n) (base stride : Fin n → Int)
    (state : Nat → State) (input : Nat → Input) (step : State → Input → State → Prop)
    (last : Nat) (checked : checkRounds rows base stride last = true)
    (decode : ∀ k : Nat, satisfies rows (atRound base stride k) →
      step (state k) (input k) (state (k + 1))) :
    BlockRun step (state 0) ((List.range (last + 1)).map input) (state (last + 1)) := by
  have all := (checkRoundsExact rows base stride last).mp checked
  have suffix (count start : Nat) (bound : start + count ≤ last + 1) :
      BlockRun step (state start) ((List.range' start count).map input) (state (start + count)) := by
    induction count generalizing start with
    | zero => simpa using (BlockRun.done (step := step) (s := state start))
    | succ count ih =>
      rw [List.range'_succ, List.map_cons]
      have rest := ih (start + 1) (by omega)
      rw [show start + 1 + count = start + (count + 1) by omega] at rest
      exact .push (decode start (all start (by omega))) rest
  simpa [List.range_eq_range'] using suffix (last + 1) 0 (by omega)


/-- Prefix, repeated blocks, and exit witnesses use the same concrete
relation, so their input lists form a replayable witness. -/
theorem BlockRun.append {step : State → Input → State → Prop}
    (prefixRun : BlockRun step s before t) (suffixRun : BlockRun step t after u) :
    BlockRun step s (before ++ after) u := by
  induction prefixRun with
  | done => exact suffixRun
  | push edge _ ih => exact .push edge (ih suffixRun)

theorem BlockRun.reachable {step : State → Input → State → Prop}
    {initial : State → Prop} (path : BlockRun step s actions t)
    (start : Reach initial (fun x y => ∃ input, step x input y) s) :
    Reach initial (fun x y => ∃ input, step x input y) t := by
  induction path with
  | done => exact start
  | push edge _ ih => exact ih (.next start ⟨_, edge⟩)

/-- Independent environment-chosen increments fill exactly the capped
coordinate box in one operation. This is existential over the input.
Coupled input restrictions must also be checked in the rule relation. -/
def CappedJump (cap before input after : Fin n → Int) : Prop :=
  ∀ i, 0 ≤ input i ∧ after i = before i + input i ∧ after i ≤ cap i

theorem cappedJumpExact (cap before after : Fin n → Int) :
    (∃ input, CappedJump cap before input after) ↔
      ∀ i, before i ≤ after i ∧ after i ≤ cap i := by
  constructor
  · rintro ⟨input, edge⟩ i
    obtain ⟨nonneg, update, upper⟩ := edge i
    exact ⟨by omega, upper⟩
  · intro box
    refine ⟨fun i => after i - before i, fun i => ?_⟩
    obtain ⟨lower, upper⟩ := box i
    change 0 ≤ after i - before i ∧ after i = before i + (after i - before i) ∧ after i ≤ cap i
    exact ⟨by omega, by omega, upper⟩

/-- An example closure obligation for two coupled counters. Coordinates
0 and 1 are the pre-state and 2 and 3 are the post-state. Coverage of the
relation can be proved separately for any input-dependent transfer. -/
private def conserveSum (limit : Int) : ClosureCase 4 :=
  { before := [⟨fun i => if i.val < 2 then 1 else 0, limit⟩]
    relation := [⟨fun i => if i.val < 2 then -1 else 1, 0⟩]
    after := [⟨fun i => if i.val < 2 then 0 else 1, limit⟩]
    proofs := [.add (.input 0) (.add (.input 1) (.input 2))] }

example (limit : Int) : (conserveSum limit).check = true := by
  simp [conserveSum, ClosureCase.check, checkImplication, checkUnsat, derive, add,
    Row.complement, indices, List.ofFn_succ]
  omega

-- The input is 3 + round and the state is the round counter. The witness
-- contains a progression and two bounds, regardless of the interval width.
example : BlockRun (fun (s a t : Nat) => 3 ≤ a ∧ a ≤ 1000003 ∧ t = s + 1)
    0 ((List.range 1000001).map (fun k => k + 3)) 1000001 := by
  apply repeatWithInputs
    ([⟨fun _ => -1, -3⟩, ⟨fun _ => 1, 1000003⟩] : Formula 1)
    (fun _ => 3) (fun _ => 1) id (fun k => k + 3) _ 1000000
  · decide
  · intro k valid
    have upper := valid ⟨fun _ => 1, 1000003⟩ (by simp)
    simp [holds, eval, dot, List.ofFn_succ, atRound] at upper
    exact ⟨by omega, by omega, rfl⟩

/-- A leaf either supplies an integer point or proves that its cell is
empty. An empty branch may close before testing all remaining rows. -/
inductive InputCertificate (n : Nat) where
  | point : (Fin n → Int) → InputCertificate n
  | empty : Proof → InputCertificate n
  | split : InputCertificate n → InputCertificate n → InputCertificate n

def inputProfile (tests : Formula n) (x : Fin n → Int) : List Bool :=
  tests.map fun row => decide (eval row x ≤ row.rhs)

def checkInputs (domain tests : Formula n) :
    InputCertificate n → Option (List (Fin n → Int))
  | .empty proof => if checkUnsat domain proof then some [] else none
  | .point x =>
    if tests.isEmpty && evalFormula domain x then some [x] else none
  | .split yes no =>
    match tests with
    | [] => none
    | row :: rest => do
      let left ← checkInputs (row :: domain) rest yes
      let right ← checkInputs (row.complement :: domain) rest no
      return left ++ right

theorem checkInputsExact (domain tests : Formula n) (cert : InputCertificate n)
    (reps : List (Fin n → Int)) (accepted : checkInputs domain tests cert = some reps) :
    (∀ x ∈ reps, satisfies domain x) ∧
      (∀ x, satisfies domain x → ∃ y ∈ reps, inputProfile tests x = inputProfile tests y) := by
  induction cert generalizing domain tests reps with
  | empty proof =>
    by_cases ok : checkUnsat domain proof = true
    · simp [checkInputs, ok] at accepted
      subst reps
      exact ⟨by simp, fun x hx => False.elim (checkUnsatSound _ _ ok ⟨x, hx⟩)⟩
    · simp [checkInputs, ok] at accepted
  | point x =>
    cases tests with
    | nil =>
      by_cases ok : evalFormula domain x = true
      · simp [checkInputs, ok] at accepted
        subst reps
        exact ⟨by simpa using (evalFormulaExact domain x).mp ok,
          fun y _ => ⟨x, by simp, rfl⟩⟩
      · simp [checkInputs, ok] at accepted
    | cons test rest => simp [checkInputs] at accepted
  | split yes no ihYes ihNo =>
    cases tests with
    | nil => simp [checkInputs] at accepted
    | cons row rest =>
      cases left : checkInputs (row :: domain) rest yes with
      | none => simp [checkInputs, left] at accepted
      | some leftReps =>
        cases right : checkInputs (row.complement :: domain) rest no with
        | none => simp [checkInputs, left, right] at accepted
        | some rightReps =>
          simp [checkInputs, left, right] at accepted
          subst reps
          obtain ⟨leftDomain, leftCover⟩ := ihYes _ _ _ left
          obtain ⟨rightDomain, rightCover⟩ := ihNo _ _ _ right
          have prepend (r : Row n) (x : Fin n → Int) (hx : satisfies domain x)
              (hr : holds r x) : satisfies (r :: domain) x :=
            fun test member => (List.mem_cons.mp member).elim (fun eq => eq.symm ▸ hr) (hx test)
          refine ⟨?_, ?_⟩
          · intro x hx test ht
            rcases List.mem_append.mp hx with hl | hr
            · exact leftDomain x hl test (List.mem_cons_of_mem _ ht)
            · exact rightDomain x hr test (List.mem_cons_of_mem _ ht)
          · intro x hx
            by_cases passes : holds row x
            · obtain ⟨y, hy, same⟩ := leftCover x (prepend row x hx passes)
              have acceptedY := leftDomain y hy row (by simp)
              refine ⟨y, List.mem_append_left _ hy, ?_⟩
              simp [holds] at passes acceptedY
              simpa [inputProfile, passes, acceptedY] using same
            · obtain ⟨y, hy, same⟩ :=
                rightCover x (prepend row.complement x hx ((complementExact row x).mpr passes))
              have failedY := (complementExact row y).mp (rightDomain y hy row.complement (by simp))
              refine ⟨y, List.mem_append_right _ hy, ?_⟩
              have head : decide (eval row x ≤ row.rhs) = decide (eval row y ≤ row.rhs) := by
                rw [decide_eq_false (show ¬ eval row x ≤ row.rhs from passes),
                  decide_eq_false (show ¬ eval row y ≤ row.rhs from failedY)]
              change (decide (eval row x ≤ row.rhs) :: inputProfile rest x) =
                (decide (eval row y ≤ row.rhs) :: inputProfile rest y)
              rw [head, same]

/-- Full observations can include rejection, diagnostics, and the next
key. For arbitrary operation semantics preservation must be shown for
the entire effect, including any later observation represented in it. -/
theorem inputRepresentativesPreserve (domain tests : Formula n)
    (cert : InputCertificate n) (reps : List (Fin n → Int))
    (accepted : checkInputs domain tests cert = some reps)
    (observe : (Fin n → Int) → Result)
    (factors : ∀ x y, satisfies domain x → satisfies domain y →
      inputProfile tests x = inputProfile tests y → observe x = observe y)
    (x : Fin n → Int) (admissible : satisfies domain x) :
    ∃ y ∈ reps, satisfies domain y ∧ observe x = observe y := by
  obtain ⟨contained, cover⟩ := checkInputsExact domain tests cert reps accepted
  obtain ⟨y, hy, same⟩ := cover x admissible
  exact ⟨y, hy, contained y hy, factors x y admissible (contained y hy) same⟩


/-- Symbolic execution can express post-assignment tests by substituting
their affine expressions into the comparison rows. Result leaves may
record the selected transition, a diagnostic, or an abstract successor. -/
inductive InputDecision (n : Nat) (Result : Type) where
  | result : Result → InputDecision n Result
  | branch : Row n → InputDecision n Result → InputDecision n Result → InputDecision n Result

def InputDecision.rows : InputDecision n Result → Formula n
  | .result _ => []
  | .branch row yes no => row :: (yes.rows ++ no.rows)

def InputDecision.run (x : Fin n → Int) : InputDecision n Result → Result
  | .result out => out
  | .branch row yes no =>
    if eval row x ≤ row.rhs then yes.run x else no.run x

theorem InputDecision.runAgreement (operation : InputDecision n Result)
    (x y : Fin n → Int)
    (same : ∀ row ∈ operation.rows, (eval row x ≤ row.rhs ↔ eval row y ≤ row.rhs)) :
    operation.run x = operation.run y := by
  induction operation with
  | result => rfl
  | branch row yes no ihYes ihNo =>
    have branch := same row (by simp [InputDecision.rows])
    simp only [InputDecision.run, branch]
    rw [ihYes (fun r mem => same r (by simp [InputDecision.rows, mem])),
      ihNo (fun r mem => same r (by simp [InputDecision.rows, mem]))]

theorem checkedDecisionCoverage (domain : Formula n) (operation : InputDecision n Result)
    (cert : InputCertificate n) (reps : List (Fin n → Int))
    (accepted : checkInputs domain operation.rows cert = some reps)
    (x : Fin n → Int) (admissible : satisfies domain x) :
    ∃ y ∈ reps, satisfies domain y ∧ operation.run x = operation.run y := by
  apply inputRepresentativesPreserve domain operation.rows cert reps accepted
    (fun p => operation.run p) _ x admissible
  intro p q _ _ same
  apply operation.runAgreement
  simpa [inputProfile] using same

/-- Finite representatives exist exactly when the observable image is
finite. This criterion also applies when a stored value is read later. -/
theorem finiteRepresentativesIff (admissible : Input → Prop) (observe : Input → Result) :
    (∃ reps : List Input, (∀ y ∈ reps, admissible y) ∧
      ∀ x, admissible x → ∃ y ∈ reps, observe x = observe y) ↔
      ∃ values : List Result, ∀ x, admissible x → observe x ∈ values := by
  constructor
  · rintro ⟨reps, _, cover⟩
    refine ⟨reps.map observe, fun x hx => ?_⟩
    obtain ⟨y, member, eq⟩ := cover x hx
    exact List.mem_map.mpr ⟨y, member, eq.symm⟩
  · rintro ⟨values, covers⟩
    have lift (vs : List Result) : ∃ reps : List Input,
        (∀ y ∈ reps, admissible y) ∧
        ∀ x, admissible x → observe x ∈ vs → ∃ y ∈ reps, observe x = observe y := by
      induction vs with
      | nil => exact ⟨[], by simp, by simp⟩
      | cons v vs ih =>
        obtain ⟨reps, valid, covered⟩ := ih
        by_cases realized : ∃ y, admissible y ∧ observe y = v
        · obtain ⟨y, hy, eq⟩ := realized
          refine ⟨y :: reps, ?_, ?_⟩
          · intro x member
            exact (List.mem_cons.mp member).elim (fun same => same.symm ▸ hy) (valid x)
          · intro x hx member
            rcases List.mem_cons.mp member with atHead | inTail
            · exact ⟨y, by simp, atHead.trans eq.symm⟩
            · obtain ⟨z, hz, same⟩ := covered x hx inTail
              exact ⟨z, List.mem_cons_of_mem _ hz, same⟩
        · exact ⟨reps, valid, fun x hx member => covered x hx
            ((List.mem_cons.mp member).resolve_left (fun eq => realized ⟨x, hx, eq⟩))⟩
    obtain ⟨reps, valid, covered⟩ := lift values
    exact ⟨reps, valid, fun x hx => covered x hx (covers x hx)⟩

theorem unboundedCopyNoFiniteRepresentatives :
    ¬ ∃ reps : List Nat, ∀ input : Nat, ∃ rep ∈ reps, input = rep := by
  rintro ⟨reps, cover⟩
  have bound (xs : List Nat) (x : Nat) (mem : x ∈ xs) : x ≤ xs.sum := by
    induction xs with
    | nil => simp at mem
    | cons first rest ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | inTail
      · omega
      · have le := ih inTail
        omega
  obtain ⟨rep, member, eq⟩ := cover (reps.sum + 1)
  have le := bound reps rep member
  omega

/-- Three unbounded inputs, including a comparison reading a sum of
all three. The second, weaker test cannot be false in the first cell.
The certificate refutes that cell with two inequalities. -/
private def unboundedTests : Formula 3 :=
  [⟨fun _ => 1, 0⟩, ⟨fun _ => 1, 1⟩]

private def unboundedCertificate : InputCertificate 3 :=
  .split
    (.split (.point (fun _ => 0)) (.empty (.add (.input 0) (.input 1))))
    (.split (.point (fun i => if i = 0 then 1 else 0)) (.point (fun _ => 1)))

example : (checkInputs [] unboundedTests unboundedCertificate).isSome = true := by decide
example : (checkInputs [] unboundedTests (.point (fun _ => 0))).isSome = false := by decide
example : (checkInputs [] unboundedTests
    (.split (.empty (.input 0)) (.empty (.input 0)))).isSome = false := by decide

end SML.LinearProofChecker

namespace SML.LinearProofChecker

/-- Every linear observation of a nested rectangular affine progression
is sufficient to check at its four corners. -/
def atGrid (base outer inner : Fin n → Int) (i j : Nat) : Fin n → Int :=
  atRound (atRound base outer i) inner j

def checkGrid (rows : Formula n) (base outer inner : Fin n → Int) (lastOuter lastInner : Nat) : Bool :=
  checkRounds rows base outer lastOuter &&
    checkRounds rows (atRound base inner lastInner) outer lastOuter

private theorem gridFlip (base outer inner : Fin n → Int) (i j : Nat) :
    atGrid base outer inner i j = atRound (atRound base inner j) outer i := by
  funext axis
  simp only [atGrid, atRound]
  omega

theorem checkGridExact (rows : Formula n) (base outer inner : Fin n → Int)
    (lastOuter lastInner : Nat) :
    checkGrid rows base outer inner lastOuter lastInner = true ↔
      ∀ i ≤ lastOuter, ∀ j ≤ lastInner, satisfies rows (atGrid base outer inner i j) := by
  constructor
  · intro accepted i hi j hj
    simp only [checkGrid, Bool.and_eq_true] at accepted
    have low := (checkRoundsExact rows base outer lastOuter).mp accepted.1 i hi
    have high := (checkRoundsExact rows (atRound base inner lastInner) outer lastOuter).mp
      accepted.2 i hi
    rw [← gridFlip] at high
    change satisfies rows (atRound (atRound base outer i) inner lastInner) at high
    have ends : checkRounds rows (atRound base outer i) inner lastInner = true := by
      simp [checkRounds, (evalFormulaExact _ _).mpr low, (evalFormulaExact _ _).mpr high]
    exact (checkRoundsExact rows (atRound base outer i) inner lastInner).mp ends j hj
  · intro each
    simp only [checkGrid, Bool.and_eq_true]
    constructor
    · apply (checkRoundsExact rows base outer lastOuter).mpr
      intro i hi
      have zero : atGrid base outer inner i 0 = atRound base outer i := by
        funext axis
        simp [atGrid, atRound]
      simpa only [zero] using each i hi 0 (Nat.zero_le _)
    · apply (checkRoundsExact rows (atRound base inner lastInner) outer lastOuter).mpr
      intro i hi
      rw [← gridFlip]
      exact each i hi lastInner (Nat.le_refl _)

/-- Each row is discharged as a concrete inner block. The outer replay
concatenates those blocks, sharing the same boundary configuration. -/
theorem repeatNested (rows : Formula n) (base outer inner : Fin n → Int)
    (entry : Nat → State) (inside : Nat → Nat → State) (input : Nat → Nat → Input)
    (step : State → Input → State → Prop)
    (lastOuter lastInner : Nat)
    (checked : checkGrid rows base outer inner lastOuter lastInner = true)
    (entryEq : ∀ i, inside i 0 = entry i)
    (exitEq : ∀ i, inside i (lastInner + 1) = entry (i + 1))
    (decode : ∀ i j, satisfies rows (atGrid base outer inner i j) →
      step (inside i j) (input i j) (inside i (j + 1))) :
    BlockRun step (entry 0)
      ((List.range (lastOuter + 1)).flatMap fun i => (List.range (lastInner + 1)).map (input i))
      (entry (lastOuter + 1)) := by
  let commands := fun i => (List.range (lastInner + 1)).map (input i)
  have all := (checkGridExact rows base outer inner lastOuter lastInner).mp checked
  have row (i : Nat) (hi : i ≤ lastOuter) : BlockRun step (entry i) (commands i) (entry (i + 1)) := by
    have good := (checkRoundsExact rows (atRound base outer i) inner lastInner).mpr (all i hi)
    have run := repeatWithInputs rows (atRound base outer i) inner (inside i) (input i)
      step lastInner good (decode i)
    rw [entryEq, exitEq] at run
    exact run
  have sweep (count start : Nat) (bound : start + count ≤ lastOuter + 1) :
      BlockRun step (entry start) ((List.range' start count).flatMap commands) (entry (start + count)) := by
    induction count generalizing start with
    | zero => simpa using (BlockRun.done (step := step) (s := entry start))
    | succ count ih =>
      rw [List.range'_succ, List.flatMap_cons]
      have rest := ih (start + 1) (by omega)
      rw [show start + 1 + count = start + (count + 1) by omega] at rest
      exact (row start (by omega)).append rest
  simpa [List.range_eq_range', commands] using sweep (lastOuter + 1) 0 (by omega)

end SML.LinearProofChecker

namespace SML.LinearProofChecker.Arithmetic

inductive Comparison where
  | le | lt | ge | gt
  deriving DecidableEq

def Comparison.holds (op : Comparison) (lhs rhs : Rat) : Prop :=
  match op with
  | .le => lhs ≤ rhs
  | .lt => lhs < rhs
  | .ge => rhs ≤ lhs
  | .gt => rhs < lhs

def signed (positive : Bool) (p : Prop) : Prop := if positive then p else ¬ p

def upper (strict : Bool) (lhs rhs : Rat) : Prop :=
  if strict then lhs < rhs else lhs ≤ rhs

def normalize (positive : Bool) (op : Comparison) (lhs rhs : Rat) : Prop :=
  match positive, op with
  | true, .le | false, .gt => upper false lhs rhs
  | true, .lt | false, .ge => upper true lhs rhs
  | true, .ge | false, .lt => upper false (-lhs) (-rhs)
  | true, .gt | false, .le => upper true (-lhs) (-rhs)

private theorem neg_le_neg (a b : Rat) : -a ≤ -b ↔ b ≤ a := by
  rw [Rat.le_iff, Rat.le_iff]
  simp only [Rat.neg_num, Rat.neg_den, Int.neg_mul]
  omega

private theorem neg_lt_neg (a b : Rat) : -a < -b ↔ b < a := by
  rw [Rat.lt_iff, Rat.lt_iff]
  simp only [Rat.neg_num, Rat.neg_den, Int.neg_mul]
  omega

/-- The eight sign and comparison cases of literalConstraint on
rational atoms, with greater-than rewritten by negating the row. -/
theorem normalize_exact (positive : Bool) (op : Comparison) (lhs rhs : Rat) :
    normalize positive op lhs rhs ↔ signed positive (op.holds lhs rhs) := by
  cases positive <;> cases op <;>
    simp [normalize, signed, Comparison.holds, upper, neg_le_neg, neg_lt_neg, Rat.not_le, Rat.not_lt]

/-- Integer atoms have closed bounds after normalization. Negating one
closed bound tightens the reversed bound by exactly one integer. -/
theorem negateIntegerLE (lhs rhs : Int) : -lhs ≤ -(rhs + 1) ↔ ¬ lhs ≤ rhs := by omega

theorem negateIntegerGE (lhs rhs : Int) : lhs ≤ rhs - 1 ↔ ¬ rhs ≤ lhs := by omega

/-- The bound used by check-unsat.cjs before division by the coefficient
gcd. A strict bound loses one only if it is already an integer. -/
def integerBound (strict : Bool) (rhs : Rat) : Int :=
  if strict && decide ((rhs.floor : Rat) = rhs) then rhs.floor - 1 else rhs.floor

theorem integerBound_exact (strict : Bool) (lhs : Int) (rhs : Rat) :
    lhs ≤ integerBound strict rhs ↔ upper strict (lhs : Rat) rhs := by
  cases strict
  · simpa [integerBound, upper] using (Rat.le_floor_iff (x := lhs) (a := rhs))
  · by_cases integral : (rhs.floor : Rat) = rhs
    · have strictCast : (lhs : Rat) < rhs ↔ lhs < rhs.floor := by
        calc
          (lhs : Rat) < rhs ↔ (lhs : Rat) < (rhs.floor : Rat) := by rw [integral]
          _ ↔ lhs < rhs.floor := Rat.intCast_lt_intCast
      simp only [integerBound, upper, Bool.true_and, decide_eq_true_eq, if_pos integral,
        if_true, strictCast]
      omega
    · simp only [integerBound, upper, Bool.true_and, decide_eq_true_eq, if_neg integral, if_true]
      constructor
      · intro h
        have hr := (Rat.le_floor_iff (a := rhs)).mp h
        apply Rat.lt_of_le_of_ne hr
        intro eq
        have reverse : rhs.floor ≤ lhs := Rat.intCast_le_intCast.mp (eq ▸ Rat.floor_le rhs)
        exact integral (congrArg (fun x : Int => (x : Rat)) (Int.le_antisymm reverse h) |>.trans eq)
      · exact fun h => Rat.le_floor_iff.mpr (Rat.le_of_lt h)

/-- Exact integer rounding of a row whose left-hand coefficients have
already been cleared to integers and are divisible by a positive gcd. -/
theorem roundRow_exact (coefficient value : Fin n → Int) (rhs : Rat) (strict : Bool)
    (g : Int) (positive : 0 < g) (divides : ∀ i, g ∣ coefficient i) :
    holds (divide g ⟨coefficient, integerBound strict rhs⟩) value ↔
      upper strict (dot (indices n) coefficient value : Rat) rhs := by
  have restore : (fun i => g * (coefficient i / g)) = coefficient := by
    funext i
    exact Int.mul_ediv_cancel' (divides i)
  unfold holds eval divide
  change dot (indices n) (fun i => coefficient i / g) value ≤ integerBound strict rhs / g ↔ _
  rw [Int.le_ediv_iff_mul_le positive, Int.mul_comm _ g, ← dotScale, restore, integerBound_exact]

structure RationalRow (n : Nat) where
  coefficient : Fin n → Rat
  rhs : Rat
  strict : Bool

def rationalDot (is : List (Fin n)) (c v : Fin n → Rat) : Rat :=
  (is.map fun i => c i * v i).sum

def RationalRow.holds (row : RationalRow n) (value : Fin n → Rat) : Prop :=
  upper row.strict (rationalDot (indices n) row.coefficient value) row.rhs

theorem rationalDot_scale (is : List (Fin n)) (c v : Fin n → Rat) (a : Rat) :
    rationalDot is (fun i => a * c i) v = a * rationalDot is c v := by
  induction is with
  | nil => simp [rationalDot]
  | cons i rest ih =>
    change a * c i * v i + rationalDot rest _ v = a * (c i * v i + rationalDot rest c v)
    rw [ih, Rat.mul_add, Rat.mul_assoc]

private theorem rationalDot_combination (is : List (Fin n))
    (p q v : Fin n → Rat) (a b : Rat) :
    rationalDot is (fun i => a * p i + b * q i) v =
      a * rationalDot is p v + b * rationalDot is q v := by
  induction is with
  | nil => simp [rationalDot, Rat.add_zero]
  | cons i rest ih =>
    change (a * p i + b * q i) * v i + rationalDot rest _ v =
      a * (p i * v i + rationalDot rest p v) + b * (q i * v i + rationalDot rest q v)
    rw [ih, Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
    simp only [Rat.add_assoc, Rat.add_left_comm]

private theorem upper_scale {x y a : Rat} (strict : Bool) (positive : 0 < a) :
    upper strict x y → upper strict (a * x) (a * y) := by
  cases strict
  · exact fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt positive)
  · exact fun h => Rat.mul_lt_mul_of_pos_left h positive

private theorem rat_add_le {a b x y : Rat} (h : x ≤ a) (k : y ≤ b) :
    x + y ≤ a + b :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

private theorem rat_add_lt_left {a b x y : Rat} (h : x < a) (k : y ≤ b) :
    x + y < a + b := by
  apply Rat.not_le.mp
  intro reverse
  apply Rat.not_le.mpr h
  exact Rat.add_le_add_right.mp (Rat.le_trans (Rat.add_le_add_left.mpr k) reverse)

private theorem upper_add {a b x y : Rat} (p q : Bool) :
    upper p x a → upper q y b → upper (p || q) (x + y) (a + b) := by
  cases p <;> cases q
  · exact rat_add_le
  · intro h k
    rw [Rat.add_comm x y, Rat.add_comm a b]
    exact rat_add_lt_left k h
  · exact rat_add_lt_left
  · exact fun h k => rat_add_lt_left h (Rat.le_of_lt k)

private theorem upper_scale_exact {x y a : Rat} (strict : Bool) (positive : 0 < a) :
    upper strict (a * x) (a * y) ↔ upper strict x y := by
  refine ⟨?_, upper_scale strict positive⟩
  cases strict
  · intro valid
    apply Rat.not_lt.mp
    intro reversed
    exact (Rat.not_le.mpr (Rat.mul_lt_mul_of_pos_left reversed positive)) valid
  · intro valid
    apply Rat.not_le.mp
    intro reversed
    exact (Rat.not_lt.mpr (Rat.mul_le_mul_of_nonneg_left reversed (Rat.le_of_lt positive))) valid

def Comparison.reverse : Comparison → Comparison
  | .le => .ge
  | .lt => .gt
  | .ge => .le
  | .gt => .lt

theorem comparison_move_constant_exact (op : Comparison) (lhs constant : Rat) :
    op.holds (lhs + constant) 0 ↔ op.holds lhs (-constant) := by
  have cancel : -constant + constant = 0 := Rat.neg_add_cancel _
  cases op
  · change lhs + constant ≤ 0 ↔ lhs ≤ -constant
    rw [← cancel, Rat.add_le_add_right]
  · change lhs + constant < 0 ↔ lhs < -constant
    rw [← cancel, ← Rat.not_le, ← Rat.not_le, Rat.add_le_add_right]
  · change 0 ≤ lhs + constant ↔ -constant ≤ lhs
    rw [← cancel, Rat.add_le_add_right]
  · change 0 < lhs + constant ↔ -constant < lhs
    rw [← cancel, ← Rat.not_le, ← Rat.not_le, Rat.add_le_add_right]

theorem comparison_sub_exact (op : Comparison) (lhs rhs : Rat) :
    op.holds (lhs - rhs) 0 ↔ op.holds lhs rhs := by
  have negNeg : -(-rhs) = rhs := by
    apply Rat.add_right_cancel (-rhs)
    rw [Rat.neg_add_cancel, Rat.add_neg_cancel]
  rw [Rat.sub_eq_add_neg, comparison_move_constant_exact, negNeg]

theorem equality_as_bounds (lhs rhs : Rat) :
    (Comparison.le.holds lhs rhs ∧ Comparison.ge.holds lhs rhs) ↔ lhs = rhs :=
  ⟨fun h => Rat.le_antisymm h.1 h.2, fun eq => eq ▸ ⟨Rat.le_refl, Rat.le_refl⟩⟩

private theorem comparison_positive {a x y : Rat} (op : Comparison) (positive : 0 < a) :
    op.holds (a * x) (a * y) ↔ op.holds x y := by
  cases op
  · exact upper_scale_exact false positive
  · exact upper_scale_exact true positive
  · exact upper_scale_exact false positive
  · exact upper_scale_exact true positive

private theorem comparison_negate (op : Comparison) (x y : Rat) :
    op.reverse.holds (-x) (-y) ↔ op.holds x y := by
  cases op <;> simp [Comparison.reverse, Comparison.holds, neg_le_neg, neg_lt_neg]

/-- Normalizing the leading coefficient by a nonzero factor preserves
the comparison when a negative factor reverses its direction. -/
theorem comparison_scale_exact (op : Comparison) (a x y : Rat) (nonzero : a ≠ 0) :
    (if a < 0 then op.reverse else op).holds (a * x) (a * y) ↔ op.holds x y := by
  by_cases negative : a < 0
  · have positive : 0 < -a := by
      exact (neg_lt_neg 0 a).mpr negative
    have factor (v : Rat) : a * v = -((-a) * v) := by
      rw [Rat.neg_mul]
      apply Rat.add_right_cancel (-(a * v))
      rw [Rat.add_neg_cancel, Rat.neg_add_cancel]
    rw [if_pos negative, factor x, factor y, comparison_negate,
      comparison_positive op positive]
  · have positive : 0 < a :=
      Rat.lt_of_le_of_ne (Rat.not_lt.mp negative) (Ne.symm nonzero)
    rw [if_neg negative]
    exact comparison_positive op positive

/-- The four branches used by bound() for an integral left-hand side. -/
def roundComparison (op : Comparison) (rhs : Rat) : Comparison × Int :=
  match op with
  | .le => (.le, rhs.floor)
  | .lt => (.le, rhs.ceil - 1)
  | .ge => (.ge, rhs.ceil)
  | .gt => (.ge, rhs.floor + 1)

theorem roundComparison_exact (op : Comparison) (lhs : Int) (rhs : Rat) :
    (roundComparison op rhs).1.holds (lhs : Rat) ((roundComparison op rhs).2 : Rat) ↔
      op.holds (lhs : Rat) rhs := by
  cases op
  · simpa [roundComparison, Comparison.holds, Rat.intCast_le_intCast] using
      (Rat.le_floor_iff (x := lhs) (a := rhs))
  · simp only [roundComparison, Comparison.holds, Rat.intCast_le_intCast, Rat.ceil_eq_neg_floor_neg]
    have equivalence : (-rhs).floor < -lhs ↔ (lhs : Rat) < rhs := by
      rw [Rat.floor_lt_iff, Rat.intCast_neg, neg_lt_neg]
    rw [← equivalence]
    omega
  · simp only [roundComparison, Comparison.holds, Rat.intCast_le_intCast, Rat.ceil_eq_neg_floor_neg]
    have equivalence : -lhs ≤ (-rhs).floor ↔ rhs ≤ (lhs : Rat) := by
      rw [Rat.le_floor_iff, Rat.intCast_neg, neg_le_neg]
    rw [← equivalence]
    omega
  · simp only [roundComparison, Comparison.holds, Rat.intCast_le_intCast, ← Rat.floor_lt_iff]
    omega

private theorem rationalDot_cleared (is : List (Fin n)) (source : Fin n → Rat)
    (c v : Fin n → Int) (multiplier : Rat)
    (clears : ∀ i, multiplier * source i = (c i : Rat)) :
    multiplier * rationalDot is source (fun i => (v i : Rat)) = (dot is c v : Rat) := by
  induction is with
  | nil => simp [rationalDot, dot]
  | cons i rest ih =>
    change multiplier * (source i * (v i : Rat) + rationalDot rest source _) =
      ((c i * v i + dot rest c v : Int) : Rat)
    rw [Rat.mul_add, ← Rat.mul_assoc, clears, ih, Rat.intCast_add, Rat.intCast_mul]

/-- A positive common multiplier may be supplied by a checker. If it
clears each rational coefficient, the rounded and gcd-divided integer
row has exactly the same integer solutions as the rational original. -/
theorem clearAndRound_exact (row : RationalRow n) (value coefficient : Fin n → Int)
    (multiplier : Rat) (multiplierPos : 0 < multiplier)
    (clears : ∀ i, multiplier * row.coefficient i = (coefficient i : Rat))
    (g : Int) (gPos : 0 < g) (divides : ∀ i, g ∣ coefficient i) :
    holds (divide g ⟨coefficient, integerBound row.strict (multiplier * row.rhs)⟩) value ↔
      row.holds (fun i => (value i : Rat)) := by
  rw [roundRow_exact coefficient value _ _ _ gPos divides, RationalRow.holds,
    ← rationalDot_cleared _ _ _ _ multiplier clears]
  exact upper_scale_exact row.strict multiplierPos

/-- The positive-weight Fourier–Motzkin row generated by infeasible().
The sign preconditions ensure that strictness survives on either parent. -/
def eliminatePair (column : Fin n) (p q : RationalRow n) : RationalRow n :=
  let a := -q.coefficient column
  let b := p.coefficient column
  ⟨fun i => a * p.coefficient i + b * q.coefficient i,
    a * p.rhs + b * q.rhs, p.strict || q.strict⟩

theorem eliminatePair_zero (column : Fin n) (p q : RationalRow n) :
    (eliminatePair column p q).coefficient column = 0 := by
  simp [eliminatePair, Rat.neg_mul, Rat.mul_comm _ (p.coefficient column), Rat.neg_add_cancel]

theorem eliminatePair_sound (column : Fin n) (p q : RationalRow n) (value : Fin n → Rat)
    (pSign : 0 < p.coefficient column) (qSign : 0 < -q.coefficient column)
    (hp : p.holds value) (hq : q.holds value) :
    (eliminatePair column p q).holds value := by
  unfold RationalRow.holds eliminatePair
  rw [rationalDot_combination]
  exact upper_add _ _ (upper_scale _ qSign hp) (upper_scale _ pSign hq)

theorem inconsistent_constant (row : RationalRow n)
    (zero : ∀ i, row.coefficient i = 0) (inconsistent : ¬ upper row.strict 0 row.rhs) :
    ∀ value, ¬ row.holds value := by
  intro value satisfies
  have allZero (is : List (Fin n)) : rationalDot is row.coefficient value = 0 := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      change row.coefficient i * value i + rationalDot rest row.coefficient value = 0
      simp [zero i, ih, Rat.add_zero]
  apply inconsistent
  simpa only [RationalRow.holds, allZero] using satisfies

/-- Only variables marked integral are constrained to integer values. -/
def RespectsIntegrality (integers : Fin n → Bool) (value : Fin n → Rat) : Prop :=
  ∀ i, integers i = true → ∃ z : Int, value i = (z : Rat)

def clearedCoefficient (row : RationalRow n) (multiplier : Rat) (i : Fin n) : Int :=
  (multiplier * row.coefficient i).floor

def roundedRow (row : RationalRow n) (multiplier : Rat) (divisor : Int) : RationalRow n :=
  let result : Row n := divide divisor
    ⟨clearedCoefficient row multiplier, integerBound row.strict (multiplier * row.rhs)⟩
  ⟨fun i => (result.coefficient i : Rat), (result.rhs : Rat), false⟩

/-- Check the supplied multiplier and divisor by equality and divisibility.
Any positive values satisfying these checks suffice. -/
def checkRounding (integers : Fin n → Bool) (row : RationalRow n)
    (multiplier : Rat) (divisor : Int) : Bool :=
  decide (0 < multiplier ∧ 0 < divisor) &&
    (indices n).all (fun i =>
      decide (row.coefficient i = 0 ∨ integers i = true) &&
      decide (multiplier * row.coefficient i = (clearedCoefficient row multiplier i : Rat)) &&
      decide (divisor ∣ clearedCoefficient row multiplier i))

private theorem rationalDot_on_support (is : List (Fin n)) (c v w : Fin n → Rat)
    (agree : ∀ i, c i ≠ 0 → v i = w i) :
    rationalDot is c v = rationalDot is c w := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    change c i * v i + rationalDot rest c v = c i * w i + rationalDot rest c w
    rw [ih]
    by_cases zero : c i = 0
    · simp [zero]
    · rw [agree i zero]

private theorem rationalDot_integer (is : List (Fin n)) (c v : Fin n → Int) :
    rationalDot is (fun i => (c i : Rat)) (fun i => (v i : Rat)) = (dot is c v : Rat) := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    change (c i : Rat) * (v i : Rat) + rationalDot rest _ _ =
      ((c i * v i + dot rest c v : Int) : Rat)
    rw [ih, Rat.intCast_add, Rat.intCast_mul]

/-- The dot product is integral if each nonzero coefficient and its
corresponding value are integral. Other coordinates are unrestricted. -/
theorem rationalDot_integral (c v : Fin n → Rat)
    (coefficients : ∀ i, ((c i).floor : Rat) = c i)
    (values : ∀ i, c i ≠ 0 → ((v i).floor : Rat) = v i) :
    rationalDot (indices n) c v =
      (dot (indices n) (fun i => (c i).floor) (fun i => (v i).floor) : Rat) := by
  rw [rationalDot_on_support _ _ _ _ (fun i h => (values i h).symm)]
  have coefficientEq : c = fun i => ((c i).floor : Rat) :=
    funext fun i => (coefficients i).symm
  refine (congrArg (fun f => rationalDot (indices n) f (fun i => ((v i).floor : Rat))) coefficientEq).trans ?_
  exact rationalDot_integer _ _ _

/-- Rounding is exact on the mixed domain when only integral variables
have nonzero coefficients in the rounded row. -/
theorem checkRounding_exact (integers : Fin n → Bool) (row : RationalRow n)
    (multiplier : Rat) (divisor : Int) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (checked : checkRounding integers row multiplier divisor = true) :
    (roundedRow row multiplier divisor).holds value ↔ row.holds value := by
  simp only [checkRounding, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  have facts := fun i => checked.2 i (allIndices i)
  have agrees (i : Fin n) (nonzero : row.coefficient i ≠ 0) :
      value i = ((value i).floor : Rat) := by
    obtain ⟨z, eq⟩ := respects i ((facts i).1.1.resolve_left nonzero)
    simp [eq, Rat.floor_intCast]
  let before := divide divisor
    (⟨clearedCoefficient row multiplier, integerBound row.strict (multiplier * row.rhs)⟩ : Row n)
  have afterAgrees (i : Fin n) (nonzero : (before.coefficient i : Rat) ≠ 0) :
      value i = ((value i).floor : Rat) := by
    apply agrees i
    intro zero
    apply nonzero
    simp [before, divide, clearedCoefficient, zero, show (0 : Rat).floor = 0 from rfl]
  have sourceDot := rationalDot_on_support (indices n) row.coefficient value
    (fun i => ((value i).floor : Rat)) agrees
  have targetDot := rationalDot_on_support (indices n) (fun i => (before.coefficient i : Rat)) value
    (fun i => ((value i).floor : Rat)) afterAgrees
  change (⟨fun i => (before.coefficient i : Rat), (before.rhs : Rat), false⟩ : RationalRow n).holds value ↔
    row.holds value
  unfold RationalRow.holds
  rw [sourceDot, targetDot, rationalDot_integer]
  simp only [upper, Bool.false_eq_true, if_false, Rat.intCast_le_intCast]
  exact clearAndRound_exact row (fun i => (value i).floor) _ multiplier checked.1.1
    (fun i => (facts i).1.2) divisor checked.1.2 (fun i => (facts i).2)

/-- Explicit parents avoid trusting the search order or size cutoff of the
eliminator. A certificate can name any derived pair of opposite signs. -/
inductive Elimination (n : Nat) where
  | input (index : Nat)
  | pair (column : Fin n) (positive negative : Elimination n)
  | round (multiplier : Rat) (divisor : Int) (parent : Elimination n)

def deriveMixed (base : List (RationalRow n)) (integers : Fin n → Bool) :
    Elimination n → Option (RationalRow n)
  | .input index => base[index]?
  | .pair column positive negative => do
    let p ← deriveMixed base integers positive
    let q ← deriveMixed base integers negative
    if 0 < p.coefficient column ∧ 0 < -q.coefficient column
    then some (eliminatePair column p q)
    else none
  | .round multiplier divisor parent => do
    let row ← deriveMixed base integers parent
    if checkRounding integers row multiplier divisor then
      some (roundedRow row multiplier divisor)
    else none

theorem deriveMixed_sound (base : List (RationalRow n)) (integers : Fin n → Bool)
    (value : Fin n → Rat) (respects : RespectsIntegrality integers value)
    (valid : ∀ row ∈ base, row.holds value) (proof : Elimination n) (result : RationalRow n)
    (computed : deriveMixed base integers proof = some result) :
    result.holds value := by
  induction proof generalizing result with
  | input index => exact valid _ (List.mem_of_getElem? computed)
  | pair column positive negative ihp ihq =>
    cases hp : deriveMixed base integers positive with
    | none => simp [deriveMixed, hp] at computed
    | some p =>
      cases hq : deriveMixed base integers negative with
      | none => simp [deriveMixed, hp, hq] at computed
      | some q =>
        by_cases signs : 0 < p.coefficient column ∧ 0 < -q.coefficient column
        · have eq : eliminatePair column p q = result := by
            simpa [deriveMixed, hp, hq, signs] using computed
          rw [← eq]
          exact eliminatePair_sound _ _ _ _ signs.1 signs.2 (ihp _ hp) (ihq _ hq)
        · simp [deriveMixed, hp, hq, signs] at computed

  | round multiplier divisor parent ih =>
    cases hp : deriveMixed base integers parent with
    | none => simp [deriveMixed, hp] at computed
    | some row =>
      by_cases validRound : checkRounding integers row multiplier divisor = true
      · have eq : roundedRow row multiplier divisor = result := by
          simpa [deriveMixed, hp, validRound] using computed
        rw [← eq]
        exact (checkRounding_exact integers row multiplier divisor value respects validRound).mpr (ih _ hp)
      · simp [deriveMixed, hp, validRound] at computed

def deriveRational (base : List (RationalRow n)) (proof : Elimination n) :
    Option (RationalRow n) := deriveMixed base (fun _ => false) proof

theorem deriveRational_sound (base : List (RationalRow n)) (value : Fin n → Rat)
    (valid : ∀ row ∈ base, row.holds value) (proof : Elimination n) (result : RationalRow n)
    (computed : deriveRational base proof = some result) : result.holds value :=
  deriveMixed_sound base (fun _ => false) value (by simp [RespectsIntegrality])
    valid proof result computed

def checkConstantConflict (row : RationalRow n) : Bool :=
  (indices n).all (fun i => decide (row.coefficient i = 0)) &&
    if row.strict then decide (row.rhs ≤ 0) else decide (row.rhs < 0)

theorem checkConstantConflict_sound (row : RationalRow n)
    (checked : checkConstantConflict row = true) (value : Fin n → Rat) :
    ¬ row.holds value := by
  simp only [checkConstantConflict, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  have inconsistent : ¬ upper row.strict 0 row.rhs := by
    cases h : row.strict <;> simp [h, upper, Rat.not_le, Rat.not_lt] at *
    · exact checked.2
    · exact checked.2
  exact inconsistent_constant row (fun i => checked.1 i (allIndices i)) inconsistent value

def checkMixedUnsat (base : List (RationalRow n)) (integers : Fin n → Bool)
    (proof : Elimination n) : Bool :=
  match deriveMixed base integers proof with
  | none => false
  | some row => checkConstantConflict row

theorem checkMixedUnsat_sound (base : List (RationalRow n)) (integers : Fin n → Bool)
    (proof : Elimination n) (checked : checkMixedUnsat base integers proof = true) :
    ¬ ∃ value, RespectsIntegrality integers value ∧ ∀ row ∈ base, row.holds value := by
  rintro ⟨value, respects, valid⟩
  cases computed : deriveMixed base integers proof with
  | none => simp [checkMixedUnsat, computed] at checked
  | some row =>
    exact checkConstantConflict_sound row (by simpa [checkMixedUnsat, computed] using checked)
      value (deriveMixed_sound base integers value respects valid proof row computed)

def checkRationalUnsat (base : List (RationalRow n)) (proof : Elimination n) : Bool :=
  checkMixedUnsat base (fun _ => false) proof

theorem checkRationalUnsat_sound (base : List (RationalRow n)) (proof : Elimination n)
    (checked : checkRationalUnsat base proof = true) :
    ¬ ∃ value, ∀ row ∈ base, row.holds value := by
  rintro ⟨value, valid⟩
  exact checkMixedUnsat_sound base (fun _ => false) proof checked
    ⟨value, by simp [RespectsIntegrality], valid⟩

/-- A shared elimination certificate appends one checked row at a time.
An out-of-range or forward reference is rejected during replay. -/
inductive IndexedStep (n : Nat)
  | pair (column : Fin n) (positive negative : Nat)
  | round (multiplier : Rat) (divisor : Int) (parent : Nat)

def IndexedStep.proof : IndexedStep n → Elimination n
  | .pair column positive negative => .pair column (.input positive) (.input negative)
  | .round multiplier divisor parent => .round multiplier divisor (.input parent)

def replayIndexed (integers : Fin n → Bool) (rows : Array (RationalRow n)) :
    List (IndexedStep n) → Option (Array (RationalRow n))
  | [] => some rows
  | step :: rest => do
    let row ← deriveMixed rows.toList integers step.proof
    replayIndexed integers (rows.push row) rest

theorem replayIndexed_sound (integers : Fin n → Bool) (value : Fin n → Rat)
    (respects : RespectsIntegrality integers value)
    (steps : List (IndexedStep n)) (rows final : Array (RationalRow n))
    (valid : ∀ row ∈ rows, row.holds value)
    (replayed : replayIndexed integers rows steps = some final) :
    ∀ row ∈ final, row.holds value := by
  induction steps generalizing rows with
  | nil =>
    have eq : rows = final := by simpa [replayIndexed] using replayed
    exact eq ▸ valid
  | cons step rest ih =>
    cases derived : deriveMixed rows.toList integers step.proof with
    | none => simp [replayIndexed, derived] at replayed
    | some newRow =>
      have remaining : replayIndexed integers (rows.push newRow) rest = some final := by
        simpa [replayIndexed, derived] using replayed
      apply ih _ _ remaining
      intro row h
      rcases Array.mem_push.mp h with old | rfl
      · exact valid row old
      · exact deriveMixed_sound _ _ _ respects
          (fun r member => valid r (Array.mem_toList_iff.mp member)) _ _ derived

def checkIndexedUnsat (base : List (RationalRow n)) (integers : Fin n → Bool)
    (steps : List (IndexedStep n)) (conclusion : Nat) : Bool :=
  match replayIndexed integers base.toArray steps with
  | none => false
  | some rows => (rows[conclusion]?).any checkConstantConflict

theorem checkIndexedUnsat_sound (base : List (RationalRow n)) (integers : Fin n → Bool)
    (steps : List (IndexedStep n)) (conclusion : Nat)
    (checked : checkIndexedUnsat base integers steps conclusion = true) :
    ¬ ∃ value, RespectsIntegrality integers value ∧ ∀ row ∈ base, row.holds value := by
  rintro ⟨value, respects, valid⟩
  cases replayed : replayIndexed integers base.toArray steps with
  | none => simp [checkIndexedUnsat, replayed] at checked
  | some rows =>
    cases final : rows[conclusion]? with
    | none => simp [checkIndexedUnsat, replayed, final] at checked
    | some row =>
      have rowValid := replayIndexed_sound integers value respects steps base.toArray rows
        (fun r member => valid r (by simpa using member)) replayed row (Array.mem_of_getElem? final)
      exact checkConstantConflict_sound row (by simpa [checkIndexedUnsat, replayed, final] using checked)
        value rowValid

end SML.LinearProofChecker.Arithmetic

namespace SML.LinearProofChecker.Arithmetic.Linearization

structure Affine (n : Nat) where
  coefficient : Fin n → Rat
  constant : Rat

def Affine.eval (form : Affine n) (value : Fin n → Rat) : Rat :=
  rationalDot (indices n) form.coefficient value + form.constant

def Affine.literal (n : Nat) (c : Rat) : Affine n := ⟨fun _ => 0, c⟩

def Affine.variable (i : Fin n) : Affine n :=
  ⟨fun j => if j = i then 1 else 0, 0⟩

def Affine.scale (factor : Rat) (form : Affine n) : Affine n :=
  ⟨fun i => factor * form.coefficient i, factor * form.constant⟩

def Affine.add (left right : Affine n) : Affine n :=
  ⟨fun i => left.coefficient i + right.coefficient i, left.constant + right.constant⟩

def Affine.isConstant (form : Affine n) : Bool :=
  (indices n).all (fun i => decide (form.coefficient i = 0))

private theorem zeroDot (is : List (Fin n)) (c v : Fin n → Rat)
    (zero : ∀ i ∈ is, c i = 0) : rationalDot is c v = 0 := by
  induction is with
  | nil => rfl
  | cons i tail ih =>
    change c i * v i + rationalDot tail c v = 0
    rw [zero i (by simp), Rat.zero_mul, Rat.zero_add]
    exact ih (fun j hj => zero j (List.mem_cons_of_mem _ hj))

private theorem indices_nodup (n : Nat) : (indices n).Nodup := by
  unfold List.Nodup indices
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt unequal
  simp only [List.getElem_ofFn, id_eq] at unequal
  have eq : i = j := congrArg Fin.val unequal
  omega

private theorem variableDot (is : List (Fin n)) (v : Fin n → Rat) (i : Fin n)
    (once : is.Nodup) (member : i ∈ is) :
    rationalDot is (fun j => if j = i then 1 else 0) v = v i := by
  induction is with
  | nil => simp at member
  | cons j rest ih =>
    obtain ⟨different, distinct⟩ := List.nodup_cons.mp once
    change (if j = i then 1 else 0) * v j + rationalDot rest _ v = v i
    by_cases same : j = i
    · subst j
      have zero : ∀ k ∈ rest, (if k = i then (1 : Rat) else 0) = 0 := by
        intro k member
        apply if_neg
        intro eq
        subst k
        exact different member
      rw [if_pos rfl, Rat.one_mul, zeroDot rest _ _ zero, Rat.add_zero]
    · rw [if_neg same, Rat.zero_mul, Rat.zero_add]
      exact ih distinct ((List.mem_cons.mp member).resolve_left (Ne.symm same))

theorem literal_eval (c : Rat) (v : Fin n → Rat) : (Affine.literal n c).eval v = c := by
  unfold Affine.eval Affine.literal
  rw [zeroDot _ _ _ (fun _ _ => rfl), Rat.zero_add]

theorem variable_eval (i : Fin n) (v : Fin n → Rat) : (Affine.variable i).eval v = v i := by
  unfold Affine.eval Affine.variable
  rw [variableDot _ _ _ (indices_nodup n) (allIndices i), Rat.add_zero]

theorem scale_eval (a : Rat) (f : Affine n) (v : Fin n → Rat) :
    (f.scale a).eval v = a * f.eval v := by
  unfold Affine.eval Affine.scale
  rw [rationalDot_scale, Rat.mul_add]

theorem add_eval (a b : Affine n) (v : Fin n → Rat) :
    (a.add b).eval v = a.eval v + b.eval v := by
  unfold Affine.eval Affine.add
  have sumEq := rationalDot_combination (indices n) a.coefficient b.coefficient v 1 1
  simp only [Rat.one_mul] at sumEq
  rw [sumEq]
  simp only [Rat.add_assoc, Rat.add_left_comm]

theorem constant_eval (f : Affine n) (v : Fin n → Rat)
    (constant : f.isConstant = true) : f.eval v = f.constant := by
  simp only [Affine.isConstant, List.all_eq_true, decide_eq_true_eq] at constant
  unfold Affine.eval
  rw [zeroDot _ _ _ constant, Rat.zero_add]

/-- Core numeric terms after parsing. Over exact rational values, the
embedding of an integer into the reals does not change its value. -/
inductive Term (n : Nat) where
  | numeral (value : Rat)
  | variable (i : Fin n)
  | toReal (arg : Term n)
  | neg (arg : Term n)
  | add (left right : Term n)
  | sub (left right : Term n)
  | mul (left right : Term n)
  | div (left right : Term n)

def Term.eval (v : Fin n → Rat) : Term n → Rat
  | .numeral c => c
  | .variable i => v i
  | .toReal arg => arg.eval v
  | .neg arg => -(arg.eval v)
  | .add l r => l.eval v + r.eval v
  | .sub l r => l.eval v - r.eval v
  | .mul l r => l.eval v * r.eval v
  | .div l r => l.eval v / r.eval v

def multiply (left right : Affine n) : Option (Affine n) :=
  if left.isConstant then some (right.scale left.constant)
  else if right.isConstant then some (left.scale right.constant)
  else none

def divideByConstant (left right : Affine n) : Option (Affine n) :=
  if right.isConstant && decide (right.constant ≠ 0) then
    some (left.scale (1 / right.constant))
  else none

def linearize : Term n → Option (Affine n)
  | .numeral c => some (Affine.literal n c)
  | .variable i => some (Affine.variable i)
  | .toReal arg => linearize arg
  | .neg arg => (linearize arg).map (Affine.scale (-1))
  | .add l r => do return (← linearize l).add (← linearize r)
  | .sub l r => do return (← linearize l).add ((← linearize r).scale (-1))
  | .mul l r => do multiply (← linearize l) (← linearize r)
  | .div l r => do divideByConstant (← linearize l) (← linearize r)

private theorem multiply_eval (left right result : Affine n) (value : Fin n → Rat)
    (computed : multiply left right = some result) :
    result.eval value = left.eval value * right.eval value := by
  by_cases first : left.isConstant = true
  · have eq : right.scale left.constant = result := by simpa [multiply, first] using computed
    rw [← eq, scale_eval, constant_eval left _ first]
  · by_cases second : right.isConstant = true
    · have eq : left.scale right.constant = result := by simpa [multiply, first, second] using computed
      rw [← eq, scale_eval, constant_eval right _ second, Rat.mul_comm]
    · simp [multiply, first, second] at computed

private theorem divide_eval (left right result : Affine n) (value : Fin n → Rat)
    (computed : divideByConstant left right = some result) :
    result.eval value = left.eval value / right.eval value := by
  by_cases allowed : right.isConstant = true ∧ right.constant ≠ 0
  · have eq : left.scale (1 / right.constant) = result := by
      simpa [divideByConstant, allowed.1, allowed.2] using computed
    rw [← eq, scale_eval, constant_eval right _ allowed.1, Rat.div_def, Rat.one_mul]
    exact Rat.mul_comm _ _
  · simp [divideByConstant, allowed] at computed

/-- The supported numeric fragment has the same exact value before and
after linearization. Unsupported products and divisors never produce a row. -/
theorem linearize_sound (term : Term n) (form : Affine n) (value : Fin n → Rat)
    (computed : linearize term = some form) : form.eval value = term.eval value := by
  induction term generalizing form with
  | numeral c =>
    have eq : Affine.literal n c = form := by simpa [linearize] using computed
    rw [← eq, literal_eval]
    rfl
  | «variable» i =>
    have eq : Affine.variable i = form := by simpa [linearize] using computed
    rw [← eq, variable_eval]
    rfl
  | toReal arg ih => exact ih _ computed
  | neg arg ih =>
    cases h : linearize arg with
    | none => simp [linearize, h] at computed
    | some child =>
      have eq : child.scale (-1) = form := by simpa [linearize, h] using computed
      rw [← eq, scale_eval, ih _ h, Rat.neg_mul, Rat.one_mul]
      rfl
  | add l r ihL ihR =>
    cases hl : linearize l <;> cases hr : linearize r <;>
      simp [linearize, hl, hr] at computed
    rw [← computed, add_eval, ihL _ hl, ihR _ hr]
    rfl
  | sub l r ihL ihR =>
    cases hl : linearize l <;> cases hr : linearize r <;>
      simp [linearize, hl, hr] at computed
    rw [← computed, add_eval, scale_eval, ihL _ hl, ihR _ hr, Rat.neg_mul, Rat.one_mul]
    exact (Rat.sub_eq_add_neg _ _).symm
  | mul l r ihL ihR =>
    cases hl : linearize l <;> cases hr : linearize r <;>
      simp [linearize, hl, hr] at computed
    case some.some left right =>
      rw [multiply_eval left right form value computed, ihL _ hl, ihR _ hr]
      rfl
  | div l r ihL ihR =>
    cases hl : linearize l <;> cases hr : linearize r <;>
      simp [linearize, hl, hr] at computed
    case some.some left right =>
      rw [divide_eval left right form value computed, ihL _ hl, ihR _ hr]
      rfl

/-- A sparse coefficient table records exactly the nonzero coordinates,
in index order. Iterating only its keys has the same dot product. -/
def Affine.support (form : Affine n) : List (Fin n) :=
  (indices n).filter (fun i => decide (form.coefficient i ≠ 0))

theorem mem_support (form : Affine n) (i : Fin n) :
    i ∈ form.support ↔ form.coefficient i ≠ 0 := by
  simp [Affine.support, allIndices]

theorem support_nodup (form : Affine n) : form.support.Nodup :=
  List.Pairwise.filter _ (indices_nodup n)

theorem sparse_eval (form : Affine n) (value : Fin n → Rat) :
    rationalDot form.support form.coefficient value + form.constant = form.eval value := by
  have filterZero (is : List (Fin n)) :
      rationalDot (is.filter (fun i => decide (form.coefficient i ≠ 0))) form.coefficient value =
        rationalDot is form.coefficient value := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      by_cases zero : form.coefficient i = 0
      · simp [rationalDot, zero, Rat.zero_add] at ih ⊢
        exact ih
      · simp [rationalDot, zero] at ih ⊢
        rw [ih]
  rw [Affine.support, filterZero]
  rfl

theorem constant_iff_empty (form : Affine n) :
    form.isConstant = true ↔ form.support = [] := by
  simp only [Affine.isConstant, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro allZero
    cases hs : form.support with
    | nil => rfl
    | cons i tail =>
      have member : i ∈ form.support := by simp [hs]
      exact False.elim ((mem_support form i).mp member (allZero i (allIndices i)))
  · intro empty i _
    by_cases zero : form.coefficient i = 0
    · exact zero
    · have member := (mem_support form i).mpr zero
      simp [empty] at member

theorem sum_eval (forms : List (Affine n)) (start : Affine n) (value : Fin n → Rat) :
    (forms.foldl Affine.add start).eval value =
      (forms.map (fun form => form.eval value)).foldl (· + ·) (start.eval value) := by
  induction forms generalizing start with
  | nil => rfl
  | cons form rest ih =>
    simp only [List.foldl_cons, List.map_cons, ih, add_eval]

def subtract (left right : Affine n) : Affine n := left.add (right.scale (-1))

theorem subtract_eval (left right : Affine n) (value : Fin n → Rat) :
    (subtract left right).eval value = left.eval value - right.eval value := by
  rw [subtract, add_eval, scale_eval, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg]

theorem difference_eval (forms : List (Affine n)) (start : Affine n) (value : Fin n → Rat) :
    (forms.foldl subtract start).eval value =
      (forms.map (fun form => form.eval value)).foldl (· - ·) (start.eval value) := by
  induction forms generalizing start with
  | nil => rfl
  | cons form rest ih =>
    simp only [List.foldl_cons, List.map_cons, ih, subtract_eval]

/-- Mirrors the variadic product scan in lin(): collect scalar factors and
remember the first nonconstant form independently of the scalar. A second
nonconstant form is rejected even if the scalar has already become zero. -/
def productScan (factor : Rat) (pending : Option (Affine n)) :
    List (Affine n) → Option (Affine n)
  | [] => some (pending.elim (Affine.literal n factor) (Affine.scale factor))
  | form :: rest =>
    if form.isConstant then productScan (factor * form.constant) pending rest
    else match pending with
      | none => productScan factor (some form) rest
      | some _ => none

def productForms (forms : List (Affine n)) : Option (Affine n) :=
  productScan 1 none forms

private theorem productScan_eval (forms : List (Affine n)) (factor : Rat)
    (pending : Option (Affine n)) (out : Affine n) (value : Fin n → Rat)
    (computed : productScan factor pending forms = some out) :
    out.eval value = factor * pending.elim 1 (fun f => f.eval value) *
      (forms.map (fun f => f.eval value)).foldr (· * ·) 1 := by
  induction forms generalizing factor pending with
  | nil =>
    have eq : pending.elim (Affine.literal n factor) (Affine.scale factor) = out := by
      simpa [productScan] using computed
    rw [← eq]
    cases pending <;> simp [literal_eval, scale_eval, Rat.mul_one]
  | cons form rest ih =>
    by_cases constant : form.isConstant = true
    · have eq := ih (factor * form.constant) pending (by simpa [productScan, constant] using computed)
      rw [eq, List.map_cons, List.foldr_cons, constant_eval _ _ constant]
      simp only [Rat.mul_assoc]
      rw [← Rat.mul_assoc form.constant, Rat.mul_comm form.constant, Rat.mul_assoc]
    · cases pending with
      | none =>
        have eq := ih factor (some form) (by simpa [productScan, constant] using computed)
        rw [eq]
        simp [Rat.mul_one, Rat.mul_assoc]
      | some _ => simp [productScan, constant] at computed

theorem product_eval (forms : List (Affine n)) (out : Affine n) (value : Fin n → Rat)
    (computed : productForms forms = some out) :
    out.eval value = (forms.map (fun f => f.eval value)).foldr (· * ·) 1 := by
  simpa [Rat.one_mul] using productScan_eval forms 1 none out value computed

private theorem productScan_accepts (forms : List (Affine n)) (factor : Rat)
    (pending : Option (Affine n)) :
    (productScan factor pending forms).isSome = true ↔
      (forms.filter (fun f => !f.isConstant)).length + (if pending.isSome then 1 else 0) ≤ 1 := by
  induction forms generalizing factor pending with
  | nil => cases pending <;> simp [productScan]
  | cons form rest ih =>
    cases constant : form.isConstant
    · cases pending with
      | none =>
        simp only [productScan, constant, Bool.false_eq_true, if_false, ih, List.filter_cons,
          Bool.not_false, List.length_cons, Option.isSome_some, Option.isSome_none, if_true, Nat.add_zero]
      | some pending =>
        simp [productScan, constant]
    · simp [productScan, constant, ih]

theorem product_accepts (forms : List (Affine n)) :
    (productForms forms).isSome = true ↔
      (forms.filter (fun f => !f.isConstant)).length ≤ 1 := by
  simpa [productForms] using productScan_accepts forms 1 none

/-- Recursively linearize all arguments before applying a variadic
operation. Their order and values are preserved. -/
theorem linearize_arguments (terms : List (Term n)) (forms : List (Affine n))
    (value : Fin n → Rat) (computed : terms.mapM linearize = some forms) :
    forms.map (fun form => form.eval value) = terms.map (fun t => t.eval value) := by
  induction terms generalizing forms with
  | nil =>
    simp at computed
    simp [← computed]
  | cons head rest ih =>
    cases h : linearize head with
    | none => simp [List.mapM_cons, h] at computed
    | some form =>
      cases t : rest.mapM linearize with
      | none => simp [List.mapM_cons, h, t] at computed
      | some tail =>
        have eq : form :: tail = forms := by simpa [List.mapM_cons, h, t] using computed
        rw [← eq, List.map_cons, List.map_cons, linearize_sound _ _ _ h, ih _ t]

/-- The variadic operations use a distinguished first operand for sums
and differences. Only multiplication admits an empty argument list. -/
inductive Variadic (n : Nat) where
  | sum (head : Term n) (tail : List (Term n))
  | difference (head : Term n) (tail : List (Term n))
  | product (args : List (Term n))

def Variadic.eval (value : Fin n → Rat) : Variadic n → Rat
  | .sum head tail => (tail.map (fun t => t.eval value)).foldl (· + ·) (head.eval value)
  | .difference head tail => (tail.map (fun t => t.eval value)).foldl (· - ·) (head.eval value)
  | .product args => (args.map (fun t => t.eval value)).foldr (· * ·) 1

def Variadic.linearForm : Variadic n → Option (Affine n)
  | .sum head tail => do
    let first ← linearize head
    let forms ← tail.mapM linearize
    return forms.foldl Affine.add first
  | .difference head tail => do
    let first ← linearize head
    let forms ← tail.mapM linearize
    return forms.foldl subtract first
  | .product args => do productForms (← args.mapM linearize)

theorem variadic_sound (operation : Variadic n) (result : Affine n) (value : Fin n → Rat)
    (computed : operation.linearForm = some result) :
    result.eval value = operation.eval value := by
  cases operation with
  | sum head tail | difference head tail =>
    cases h : linearize head <;> cases t : tail.mapM linearize <;>
      simp [Variadic.linearForm, h, t] at computed
    all_goals
      rw [← computed, Variadic.eval]
      first | rw [sum_eval] | rw [difference_eval]
      rw [linearize_sound _ _ _ h, linearize_arguments _ _ _ t]
  | product args =>
    cases h : args.mapM linearize with
    | none => simp [Variadic.linearForm, h] at computed
    | some forms =>
      have resultEq : productForms forms = some result := by simpa [Variadic.linearForm, h] using computed
      rw [product_eval _ _ _ resultEq, linearize_arguments _ _ _ h]
      rfl

section VariadicExamples

private def x : Term 1 := .variable 0

#guard (Variadic.sum x [.numeral 1, .numeral 2]).linearForm.map
  (fun form => form.eval (fun _ => 3)) == some 6
#guard (Variadic.difference (.numeral 10) [x, .numeral 2]).linearForm.map
  (fun form => form.eval (fun _ => 3)) == some 5
#guard (Variadic.product [.numeral 2, x, .numeral 3]).linearForm.map
  (fun form => form.eval (fun _ => 4)) == some 24
#guard (Variadic.product [x, .numeral 0, x]).linearForm.isNone
#guard (Variadic.product [.sub x x, x]).linearForm.map
  (fun form => form.support.isEmpty) == some true

end VariadicExamples

end SML.LinearProofChecker.Arithmetic.Linearization
