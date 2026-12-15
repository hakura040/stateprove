import Init

namespace Stateprove

-- An event is enabled exactly when its partial successor exists.
variable {S E Q : Type}

inductive Run (step : S → E → Option S) (init : S) : List E → S → Prop
  | start : Run step init [] init
  | next {w s t e} : Run step init w s → step s e = some t →
      Run step init (w ++ [e]) t

def Dead (step : S → E → Option S) (s : S) : Prop :=
  ∀ e, step s e = none

structure Certificate (step : S → E → Option S) (init : S)
    (bad : S → Prop) (deadlock : Bool) where
  member : S → Prop
  initial : member init
  closed : ∀ s e t, member s → step s e = some t → member t
  excludes : ∀ s, member s → ¬ bad s
  progress : deadlock = true → ∀ s, member s → ¬ Dead step s

theorem checked_safe {step : S → E → Option S} {init : S}
    {bad : S → Prop} {d : Bool} (c : Certificate step init bad d)
    {w : List E} {s : S} (r : Run step init w s) :
    ¬ bad s ∧ (d = true → ¬ Dead step s) := by
  have m : c.member s := by
    induction r with
    | start => exact c.initial
    | next _ h ih => exact c.closed _ _ _ ih h
  exact ⟨c.excludes s m, fun hd => c.progress hd s m⟩

-- Projection may rename events (e.g. swapping two local workers).
-- Every enabled concrete step must have an abstract image. To rule
-- out deadlock the abstract system must also reflect enabledness.
theorem lift_certificate {step : S → E → Option S} {init : S}
    {bad : S → Prop} {d : Bool} {abstractStep : Q → E → Option Q}
    {abstractBad : Q → Prop} (project : S → Q)
    (c : Certificate abstractStep (project init) abstractBad d)
    (simulation : ∀ s e t, step s e = some t →
      ∃ f, abstractStep (project s) f = some (project t))
    (observes : ∀ s, bad s → abstractBad (project s))
    (blocks : d = true → ∀ s, Dead step s → Dead abstractStep (project s)) :
    Nonempty (Certificate step init bad d) := by
  refine ⟨⟨fun s => c.member (project s), c.initial, ?_, ?_, ?_⟩⟩
  · intro s e t h edge
    obtain ⟨f, hf⟩ := simulation s e t edge
    exact c.closed _ f _ h hf
  · exact fun s h b => c.excludes _ h (observes s b)
  · exact fun hd s h stuck => c.progress hd _ h (blocks hd s stuck)

def replay (step : S → E → Option S) (s : S) : List E → Option S
  | [] => some s
  | e :: es => (step s e).bind (fun t => replay step t es)

theorem replay_run {step : S → E → Option S} {init s t : S}
    {prior : List E} (p : Run step init prior s)
    (events : List E) (h : replay step s events = some t) :
    Run step init (prior ++ events) t := by
  induction events generalizing s prior with
  | nil =>
    simp [replay] at h
    subst t
    simpa using p
  | cons e es ih =>
    cases hs : step s e with
    | none => simp [replay, hs] at h
    | some u =>
      have rest : replay step u es = some t := by simpa [replay, hs] using h
      simpa using ih (Run.next p hs) rest

end Stateprove

namespace Stateprove.Exchange

-- Two one-shot clients. Replace their identity by the number finished.
-- The quotient uses one event, regardless of which concrete client moved.
inductive Count where
  | zero | one | two
deriving DecidableEq

def project : Bool × Bool → Count
  | (false, false) => .zero
  | (true, true) => .two
  | _ => .one

def clients (s : Bool × Bool) (which : Bool) : Option (Bool × Bool) :=
  if which then (if s.1 then none else some (true, s.2))
  else (if s.2 then none else some (s.1, true))

def quotient : Count → Bool → Option Count
  | .zero, _ => some .one
  | .one, _ => some .two
  | .two, _ => none

theorem simulation (s : Bool × Bool) (e : Bool) (t : Bool × Bool)
    (h : clients s e = some t) : ∃ f, quotient (project s) f = some (project t) := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> cases e <;> simp [clients] at h <;>
    subst t <;> exact ⟨false,rfl⟩

theorem blocks (s : Bool × Bool) (h : Dead clients s) : Dead quotient (project s) := by
  have left := h true
  have right := h false
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> simp [clients] at left right <;> intro e <;> rfl

theorem witness : Run clients (false,false) [true,false] (true,true) := by
  exact replay_run (prior:=[]) (s:=(false,false)) Run.start [true,false] rfl

end Stateprove.Exchange

namespace Stateprove

-- A representative that preserves bad states only in the forward
-- direction is sufficient for transferring safety. A reduction that
-- invents enabled steps cannot be used for deadlock without reflection.
theorem reduced_safe {S E Q : Type} {step : S → E → Option S} {init : S}
    {bad : S → Prop} {d : Bool} {abstractStep : Q → E → Option Q}
    {abstractBad : Q → Prop} (project : S → Q)
    (c : Certificate abstractStep (project init) abstractBad d)
    (simulation : ∀ s e t, step s e = some t →
      ∃ f, abstractStep (project s) f = some (project t))
    (observes : ∀ s, bad s → abstractBad (project s))
    (blocks : d = true → ∀ s, Dead step s → Dead abstractStep (project s))
    {events : List E} {s : S} (run : Run step init events s) :
    ¬ bad s ∧ (d = true → ¬ Dead step s) := by
  obtain ⟨concrete⟩ := lift_certificate project c simulation observes blocks
  exact checked_safe concrete run

-- A one-state counterexample to omitting the deadlock obligation.
example : Dead (fun (_ : Unit) (_ : Unit) => (none : Option Unit)) () ∧
    ¬ Dead (fun (_ : Unit) (_ : Unit) => some ()) () := by
  exact ⟨fun _ => rfl, fun h => Option.noConfusion (h ())⟩

end Stateprove

#print axioms Stateprove.reduced_safe
#print axioms Stateprove.replay_run
#print axioms Stateprove.Exchange.simulation
#print axioms Stateprove.Exchange.blocks
