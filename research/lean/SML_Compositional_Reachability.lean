import Std.Tactic

namespace SML.CompositionalReachability

inductive Path (step : S → S → Prop) (start : S) : S → Prop
  | nil : Path step start start
  | snoc : Path step start u → step u v → Path step start v

theorem Path.append (first : Path step x y) (second : Path step y z) :
    Path step x z := by
  induction second with
  | nil => exact first
  | snoc _ edge ih => exact .snoc ih edge

/-- An interleaved step acts on one coordinate and preserves all others. -/
def productStep (localStep : I → S → S → Prop) (x y : I → S) : Prop :=
  ∃ i, localStep i (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

theorem project {localStep : I → S → S → Prop} (p : Path (productStep localStep) x y) (i : I) :
    Path (localStep i) (x i) (y i) := by
  induction p with
  | nil => exact .nil
  | snoc _ edge ih =>
    obtain ⟨j, move, unchanged⟩ := edge
    by_cases h : i = j
    · subst j
      exact .snoc ih move
    · rw [← unchanged i h]
      exact ih

def replace [DecidableEq I] (x : I → S) (i : I) (s : S) : I → S :=
  fun j => if j = i then s else x j

theorem lift [DecidableEq I] (x : I → S) (i : I)
    {localStep : I → S → S → Prop} (p : Path (localStep i) a b) :
    Path (productStep localStep) (replace x i a) (replace x i b) := by
  induction p with
  | nil => exact .nil
  | snoc _ edge ih =>
    apply Path.snoc ih
    refine ⟨i, ?_, ?_⟩
    · simpa [replace] using edge
    · intro j h
      simp [replace, h]

theorem liftFrom [DecidableEq I] (x : I → S) (i : I)
    {localStep : I → S → S → Prop} (p : Path (localStep i) (x i) b) :
    Path (productStep localStep) x (replace x i b) := by
  have h : replace x i (x i) = x := by
    funext j
    by_cases same : j = i
    · subst j
      simp [replace]
    · simp [replace, same]
  simpa only [h] using lift x i p

theorem productOnList [DecidableEq I] (localStep : I → S → S → Prop)
    (x y : I → S) (indices : List I)
    (reachable : ∀ i ∈ indices, Path (localStep i) (x i) (y i)) :
    Path (productStep localStep) x (fun i => if i ∈ indices then y i else x i) := by
  induction indices with
  | nil => simpa using (Path.nil : Path (productStep localStep) x x)
  | cons first rest ih =>
    let middle := fun i => if i ∈ rest then y i else x i
    have prefixPath : Path (productStep localStep) x middle :=
      ih (fun i hi => reachable i (List.mem_cons_of_mem _ hi))
    have move : Path (localStep first) (middle first) (y first) := by
      by_cases h : first ∈ rest
      · simpa [middle, h] using (Path.nil : Path (localStep first) (y first) (y first))
      · simpa [middle, h] using reachable first (List.mem_cons_self)
    have result := prefixPath.append (liftFrom middle first move)
    have endpoint : replace middle first (y first) =
        (fun i => if i ∈ first :: rest then y i else x i) := by
      funext i
      by_cases h : i = first <;> simp [replace, middle, List.mem_cons, h]
    simpa only [endpoint] using result

theorem productReachability [DecidableEq I] (localStep : I → S → S → Prop)
    (indices : List I) (covers : ∀ i, i ∈ indices) (x y : I → S) :
    Path (productStep localStep) x y ↔
      ∀ i, Path (localStep i) (x i) (y i) := by
  constructor
  · exact project
  · intro reachable
    simpa [covers] using productOnList localStep x y indices (fun i _ => reachable i)

theorem safety [DecidableEq I] (localStep : I → S → S → Prop)
    (safe : I → S → Prop) (x : I → S) :
    (∀ y, Path (productStep localStep) x y → ∀ i, safe i (y i)) ↔
      (∀ i s, Path (localStep i) (x i) s → safe i s) := by
  constructor
  · intro global i s p
    simpa [replace] using global _ (liftFrom x i p) i
  · intro each y p i
    exact each i (y i) (project p i)

theorem counterexample [DecidableEq I] (localStep : I → S → S → Prop)
    (safe : I → S → Prop) (x : I → S) (i : I) (s : S)
    (p : Path (localStep i) (x i) s) (bad : ¬ safe i s) :
    ∃ y, Path (productStep localStep) x y ∧ ¬ safe i (y i) ∧
      (∀ j, j ≠ i → y j = x j) := by
  refine ⟨replace x i s, liftFrom x i p, ?_, ?_⟩
  · simpa [replace] using bad
  · intro j h
    simp [replace, h]


section Shared

variable {I S Shared Event : Type}

/-- A silent step preserves the shared state and updates one private coordinate. -/
def silent (localStep : Shared → I → S → S → Prop)
    (x y : Shared × (I → S)) : Prop :=
  x.1 = y.1 ∧ productStep (localStep x.1) x.2 y.2

theorem silentProject {localStep : Shared → I → S → S → Prop}
    (p : Path (silent localStep) x y) :
    x.1 = y.1 ∧ Path (productStep (localStep x.1)) x.2 y.2 := by
  induction p with
  | nil => exact ⟨rfl, .nil⟩
  | snoc _ edge ih =>
    obtain ⟨same, steps⟩ := ih
    exact ⟨same.trans edge.1, .snoc steps (same.symm ▸ edge.2)⟩

theorem silentLift {localStep : Shared → I → S → S → Prop}
    (q : Shared) (p : Path (productStep (localStep q)) x y) :
    Path (silent localStep) (q, x) (q, y) := by
  induction p with
  | nil => exact .nil
  | snoc _ edge ih => exact .snoc ih ⟨rfl, edge⟩

/-- Boundary configurations of a silent block must agree on shared state.
The private endpoints retain their identity across neighboring blocks. -/
def localBlock (localStep : Shared → I → S → S → Prop)
    (x y : Shared × (I → S)) : Prop :=
  x.1 = y.1 ∧ ∀ i, Path (localStep x.1 i) (x.2 i) (y.2 i)

theorem silentBlockIff [DecidableEq I] (localStep : Shared → I → S → S → Prop)
    (indices : List I) (covers : ∀ i, i ∈ indices) (x y : Shared × (I → S)) :
    Path (silent localStep) x y ↔ localBlock localStep x y := by
  constructor
  · intro p
    obtain ⟨same, steps⟩ := silentProject p
    exact ⟨same, project steps⟩
  · rcases x with ⟨q, a⟩
    rcases y with ⟨r, b⟩
    rintro ⟨same, paths⟩
    change q = r at same
    subst r
    exact silentLift q ((productReachability (localStep q) indices covers a b).mpr paths)

/-- A concrete execution with the exact ordered history of visible events. -/
inductive Trace (quiet : C → C → Prop) (visible : Event → C → C → Prop)
    (start : C) : List Event → C → Prop
  | nil : Trace quiet visible start [] start
  | quietStep : Trace quiet visible start history x → quiet x y →
      Trace quiet visible start history y
  | eventStep : Trace quiet visible start history x → visible event x y →
      Trace quiet visible start (history ++ [event]) y

theorem Trace.extendQuiet (t : Trace quiet visible start history x)
    (p : Path quiet x y) : Trace quiet visible start history y := by
  induction p with
  | nil => exact t
  | snoc _ edge ih => exact .quietStep ih edge

/-- Each visible step is checked at its actual endpoints, after a silent block. -/
inductive Blocks (block : C → C → Prop) (visible : Event → C → C → Prop)
    (start : C) : List Event → C → Prop
  | nil : Blocks block visible start [] start
  | snoc : Blocks block visible start history x → block x before →
      visible event before after → Blocks block visible start (history ++ [event]) after

theorem traceSplit {quiet : C → C → Prop} {visible : Event → C → C → Prop}
    (t : Trace quiet visible start history finish) :
    ∃ boundary, Blocks (Path quiet) visible start history boundary ∧
      Path quiet boundary finish := by
  induction t with
  | nil => exact ⟨_, .nil, .nil⟩
  | quietStep _ edge ih =>
    obtain ⟨boundary, blocks, tail⟩ := ih
    exact ⟨boundary, blocks, .snoc tail edge⟩
  | eventStep _ edge ih =>
    obtain ⟨_, blocks, tail⟩ := ih
    exact ⟨_, .snoc blocks tail edge, .nil⟩

theorem Blocks.convert {first second : C → C → Prop}
    (convert : ∀ x y, first x y → second x y)
    (p : Blocks first visible start history finish) :
    Blocks second visible start history finish := by
  induction p with
  | nil => exact .nil
  | snoc _ block edge ih => exact .snoc ih (convert _ _ block) edge

theorem Blocks.expand {quiet : C → C → Prop} {visible : Event → C → C → Prop}
    (p : Blocks (Path quiet) visible start history finish) :
    Trace quiet visible start history finish := by
  induction p with
  | nil => exact .nil
  | snoc _ block edge ih => exact .eventStep (ih.extendQuiet block) edge

/-- The summaries preserve every endpoint and every ordered visible history.
Visible transitions may read or update shared state and any private coordinate. -/
theorem sharedTraceIff [DecidableEq I] (localStep : Shared → I → S → S → Prop)
    (visible : Event → (Shared × (I → S)) → (Shared × (I → S)) → Prop)
    (indices : List I) (covers : ∀ i, i ∈ indices)
    (start finish : Shared × (I → S)) (history : List Event) :
    Trace (silent localStep) visible start history finish ↔
      ∃ boundary, Blocks (localBlock localStep) visible start history boundary ∧
        localBlock localStep boundary finish := by
  have equiv := silentBlockIff localStep indices covers
  constructor
  · intro t
    obtain ⟨boundary, blocks, tail⟩ := traceSplit t
    exact ⟨boundary, blocks.convert (fun x y => (equiv x y).mp), (equiv _ _).mp tail⟩
  · rintro ⟨boundary, blocks, tail⟩
    have t := (blocks.convert (fun x y => (equiv x y).mpr)).expand
    exact t.extendQuiet ((equiv boundary finish).mpr tail)


theorem sharedCounterexampleIff [DecidableEq I] (localStep : Shared → I → S → S → Prop)
    (visible : Event → (Shared × (I → S)) → (Shared × (I → S)) → Prop)
    (indices : List I) (covers : ∀ i, i ∈ indices)
    (start : Shared × (I → S)) (history : List Event)
    (safe : (Shared × (I → S)) → Prop) :
    (∃ finish, Trace (silent localStep) visible start history finish ∧ ¬ safe finish) ↔
    (∃ boundary finish, Blocks (localBlock localStep) visible start history boundary ∧
      localBlock localStep boundary finish ∧ ¬ safe finish) := by
  constructor
  · rintro ⟨finish, t, bad⟩
    obtain ⟨boundary, blocks, tail⟩ :=
      (sharedTraceIff localStep visible indices covers start finish history).mp t
    exact ⟨boundary, finish, blocks, tail, bad⟩
  · rintro ⟨boundary, finish, blocks, tail, bad⟩
    exact ⟨finish, (sharedTraceIff localStep visible indices covers start finish history).mpr
      ⟨boundary, blocks, tail⟩, bad⟩

end Shared

/-- If shared state is constant, two events can each exist in the projected
shared graph while being impossible to compose through one private state. -/
theorem sharedProjectionCanJoinIncompatibleEndpoints :
    let first : Bool → Bool → Prop := fun before after => before = false ∧ after = true
    let second : Bool → Bool → Prop := fun before after => before = false ∧ after = false
    (∃ a b, first a b) ∧ (∃ a b, second a b) ∧
      ¬ (∃ a b c, first a b ∧ second b c) := by
  dsimp
  refine ⟨⟨false, true, rfl, rfl⟩, ⟨false, false, rfl, rfl⟩, ?_⟩
  rintro ⟨_, b, _, ⟨_, after⟩, ⟨before, _⟩⟩
  cases b <;> contradiction

/-- At the same shared value, coordinatewise inclusion implies inclusion of
the concrete configurations represented by the two products. -/
theorem boxSubsumes {I S : Type} {small big : I → S → Prop}
    (h : ∀ i s, small i s → big i s) (state : I → S)
    (member : ∀ i, small i (state i)) : ∀ i, big i (state i) :=
  fun i => h i (state i) (member i)

def continuation {State : Type} (step : State → State → Prop)
    (region : State → Prop) (target : State) : Prop :=
  ∃ source, region source ∧ Path step source target

/-- Every suffix from a subsumed region is also a suffix from its cover.
The source and concrete suffix are unchanged. -/
theorem continuationMonotone {State : Type} {step : State → State → Prop}
    {small big : State → Prop} (sub : ∀ s, small s → big s)
    {target : State} (p : continuation step small target) :
    continuation step big target := by
  obtain ⟨source, member, suffix⟩ := p
  exact ⟨source, sub source member, suffix⟩

/-- A cover with concrete prefixes yields a full replayable path for
any continuation that would have been explored from a discarded region. -/
theorem recoverCoveredPath {State : Type} {step : State → State → Prop}
    {small big : State → Prop} {start target : State}
    (sub : ∀ s, small s → big s)
    (prefixes : ∀ s, big s → Path step start s)
    (p : continuation step small target) : Path step start target := by
  obtain ⟨source, member, suffix⟩ := continuationMonotone sub p
  exact (prefixes source member).append suffix

/-- A completed search can certify exact reachability through coverage:
all retained points are reachable, all initial points are retained, and
every successor of a retained point is covered by a retained region. -/
theorem coveredReachability {State : Type} (step : State → State → Prop)
    (initial covered : State → Prop)
    (sound : ∀ s, covered s → continuation step initial s)
    (roots : ∀ s, initial s → covered s)
    (closed : ∀ x y, covered x → step x y → covered y)
    (target : State) : continuation step initial target ↔ covered target := by
  constructor
  · rintro ⟨start, atRoot, path⟩
    induction path with
    | nil => exact roots start atRoot
    | snoc _ edge ih => exact closed _ _ ih edge
  · exact sound target

end SML.CompositionalReachability
