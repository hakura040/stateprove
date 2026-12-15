import Std.Tactic

namespace SML.Verification

/-- A complete ordered execution history of a relational step system. -/
inductive Runs (step : S → A → O → S → Prop) : S → List A → List O → S → Prop
  | nil (s) : Runs step s [] [] s
  | cons : step s a o t → Runs step t as os u → Runs step s (a::as) (o::os) u

def shortest (witness : Nat → Prop) (n : Nat) : Prop :=
  witness n ∧ ∀ k, witness k → n ≤ k

theorem shortest_iff {a b : Nat → Prop} (same : ∀ n, a n ↔ b n) (n : Nat) :
    shortest a n ↔ shortest b n := by
  constructor
  · intro h
    exact ⟨(same n).mp h.1, fun k hk => h.2 k ((same k).mpr hk)⟩
  · intro h
    exact ⟨(same n).mpr h.1, fun k hk => h.2 k ((same k).mp hk)⟩

/-! ## 1. Reusing audited rows after a model edit -/

/-- Old receipts and newly audited rows are independently sound; coverage
    ranges over actual transitions from *every* state in the new frontier. -/
theorem audit_equiv (old new reused checked : S → A → O → S → Prop)
    (root : S) (frontier : S → Prop)
    (initial : frontier root)
    (closed : ∀ {s a o t}, frontier s → new s a o t → frontier t)
    (oldReceipts : ∀ {s a o t}, reused s a o t → old s a o t)
    (editAgreement : ∀ {s a o t}, reused s a o t → old s a o t → new s a o t)
    (freshAudit : ∀ {s a o t}, checked s a o t → new s a o t)
    (enumeration : ∀ {s a o t}, frontier s → new s a o t → reused s a o t ∨ checked s a o t)
    (ops : List A) (out : List O) (last : S) :
    Runs new root ops out last ↔
    Runs (fun s a o t => reused s a o t ∨ checked s a o t) root ops out last := by
  constructor
  · intro h
    induction h with
    | nil s => exact .nil s
    | cons edge rest ih =>
      exact .cons (enumeration initial edge) (ih (closed initial edge))
  · intro h
    clear initial
    induction h with
    | nil s => exact .nil s
    | cons edge rest ih =>
      exact .cons (edge.elim (fun r => editAgreement r (oldReceipts r)) freshAudit) ih

/-! ## 2. Relative clock zones and simultaneous expiry -/

/-- Integer-time model. All deadlines and now shift by the same amount. -/
structure Clock where
  now : Int
  first : Int
  second : Int

inductive Expiry where
  | none | first | second | tied
  deriving DecidableEq

def shift (x : Clock) (d : Int) : Clock :=
  ⟨x.now+d,x.first+d,x.second+d⟩

def expiry (x : Clock) (dt : Int) : Expiry :=
  if x.now+dt < min x.first x.second then .none
  else if x.first = x.second then .tied
  else if x.first < x.second then .first else .second

theorem expiry_shift (x : Clock) (d dt : Int) : expiry (shift x d) dt = expiry x dt := by
  have h1 : x.now+d+dt < min (x.first+d) (x.second+d) ↔ x.now+dt < min x.first x.second := by
    omega
  have h2 : x.first+d = x.second+d ↔ x.first = x.second := by omega
  have h3 : x.first+d < x.second+d ↔ x.first < x.second := by omega
  simp only [expiry, shift, h1, h2, h3]

def advance (x : Clock) (dt : Int) : Clock := {x with now := x.now+dt}
def resetFirst (x : Clock) (duration : Int) : Clock := {x with first := x.now+duration}

theorem advance_shift (x : Clock) (d t : Int) :
    advance (shift x d) t = shift (advance x t) d := by
  simp [advance, shift, Int.add_right_comm]

theorem reset_shift (x : Clock) (d t : Int) :
    resetFirst (shift x d) t = shift (resetFirst x t) d := by
  simp [resetFirst, shift, Int.add_right_comm]

def clockTrace (x : Clock) : List Int → List Expiry
  | [] => []
  | t::ts => expiry x t :: clockTrace (advance x t) ts

theorem same_relative_times (a b : Clock)
    (l : a.first-a.now = b.first-b.now) (r : a.second-a.now = b.second-b.now)
    (times : List Int) : clockTrace a times = clockTrace b times := by
  have shiftTrace : ∀ (x : Clock) (d : Int) (ts : List Int),
      clockTrace (shift x d) ts = clockTrace x ts := by
    intro x d ts
    induction ts generalizing x with
    | nil => rfl
    | cons t ts ih => simp [clockTrace, expiry_shift, advance_shift, ih]
  have hb : b = shift a (b.now-a.now) := by
    cases a; cases b
    simp [shift] at *
    exact ⟨by omega,by omega,by omega⟩
  conv => rhs; rw [hb]
  exact (shiftTrace a _ times).symm

-- The result must retain the equality case, not only compare the order.
example : expiry ⟨0,500000,500000⟩ 500000 = .tied := by decide
example : expiry ⟨0,499999,500000⟩ 500000 = .first := by decide
example : expiry ⟨0,500001,500000⟩ 500000 = .second := by decide

/-- Timer identities in the tie order. The tie policy is an explicit input. -/
inductive TimerId where | first | second
  deriving DecidableEq

def expiryOrder (x : Clock) (dt : Int) (firstWins cancelLater : Bool) : List TimerId :=
  let a := x.now+dt ≥ x.first
  let b := x.now+dt ≥ x.second
  if a ∧ b then
    let ordered := if x.first < x.second || (x.first = x.second && firstWins)
      then [TimerId.first,.second] else [.second,.first]
    if cancelLater then ordered.take 1 else ordered
  else if a then [.first] else if b then [.second] else []

theorem expiry_order_shift (x : Clock) (d dt : Int) (tie cancel : Bool) :
    expiryOrder (shift x d) dt tie cancel = expiryOrder x dt tie cancel := by
  have h1 : x.first+d ≤ x.now+d+dt ↔ x.first ≤ x.now+dt := by omega
  have h2 : x.second+d ≤ x.now+d+dt ↔ x.second ≤ x.now+dt := by omega
  have h3 : x.first+d < x.second+d ↔ x.first < x.second := by omega
  have h4 : x.first+d = x.second+d ↔ x.first = x.second := by omega
  simp only [expiryOrder,shift,h1,h2,h3,h4]

example : expiryOrder ⟨0,500000,500000⟩ 500000 true false = [.first,.second] := by decide
example : expiryOrder ⟨0,500000,500000⟩ 500000 true true = [.first] := by decide
example : expiryOrder ⟨0,500000,500000⟩ 500000 false false = [.second,.first] := by decide

/-- Choose the earliest nonnegative delay in the same one-step due set. -/
def delayRep (x : Clock) (dt : Int) : Int :=
  max 0 (max (if x.first ≤ x.now+dt then x.first-x.now else 0)
    (if x.second ≤ x.now+dt then x.second-x.now else 0))

theorem delay_rep_order (x : Clock) (dt : Int) (nonneg : 0≤dt) (tie cancel : Bool) :
    expiryOrder x (delayRep x dt) tie cancel = expiryOrder x dt tie cancel := by
  have bounds : 0≤delayRep x dt ∧ delayRep x dt≤dt := by
    unfold delayRep
    split <;> split <;> omega
  have a : x.first ≤ x.now+delayRep x dt ↔ x.first ≤ x.now+dt := by
    constructor
    · omega
    · intro h
      unfold delayRep
      rw [if_pos h]
      omega
  have b : x.second ≤ x.now+delayRep x dt ↔ x.second ≤ x.now+dt := by
    constructor
    · omega
    · intro h
      unfold delayRep
      rw [if_pos h]
      omega
  simp only [expiryOrder,a,b]

-- A one-step delay class is not a multi-step quotient: the remaining
-- distances after the two delays can distinguish the next operation.
example : clockTrace ⟨0,5,8⟩ [1,3] ≠ clockTrace ⟨0,5,8⟩ [2,3] := by decide

/-! ## 3. Paired page generation and rendering ticket -/
namespace Generation

structure Request where
  generation : Nat
  ticket : Nat

structure Mark where
  currentPage : Bool
  latestDraw : Bool
  deriving DecidableEq

def mark (generation latest : Nat) (r : Request) : Mark :=
  ⟨decide (r.generation = generation), decide (r.ticket = latest)⟩

theorem page_bump (g t : Nat) (r : Request) (bound : r.generation ≤ g) :
    mark (g+1) t r = {mark g t r with currentPage := false} := by
  have h : r.generation ≠ g+1 := by omega
  simp [mark,h]

theorem ticket_bump (g t : Nat) (r : Request) (bound : r.ticket ≤ t) :
    mark g (t+1) r = {mark g t r with latestDraw := false} := by
  have h : r.ticket ≠ t+1 := by omega
  simp [mark,h]

def accept (m : Mark) : Bool := m.currentPage && m.latestDraw
def accepts (g t : Nat) (r : Request) : Bool := accept (mark g t r)

theorem notification_safe (g t : Nat) (r : Request) (ok : accepts g t r = true) :
    r.generation = g ∧ r.ticket = t := by
  simpa [accepts,accept,mark] using ok

-- Recombining just the separate sets of bits produces a false acceptance.
def separateFalse : List Mark := [⟨true,false⟩,⟨false,true⟩]
example : separateFalse.any accept = false := by decide
example : separateFalse.any Mark.currentPage && separateFalse.any Mark.latestDraw = true := by decide

structure State (k : Nat) where
  page : Nat
  latest : Nat
  slots : Fin k → Option Request

abbrev Abstract (k : Nat) := Fin k → Option Mark

def view (s : State k) : Abstract k := fun i => (s.slots i).map (mark s.page s.latest)

def valid (s : State k) : Prop :=
  ∀ i r, s.slots i = some r → r.generation ≤ s.page ∧ r.ticket ≤ s.latest

def put (f : Fin k → A) (i : Fin k) (v : A) : Fin k → A :=
  fun j => if j=i then v else f j

inductive Command (k : Nat) where
  | navigate | draw (i : Fin k) | complete (i : Fin k)

inductive Result where
  | moved | issued | busy | accepted | discarded | empty | overflow
  deriving DecidableEq

def finish : Option Mark → Result
  | none => .empty
  | some m => if accept m then .accepted else .discarded

def run (limit : Nat) (s : State k) : Command k → Result × State k
  | .navigate =>
    if s.page ≥ limit then (.overflow,s) else (.moved,{s with page:=s.page+1})
  | .draw i =>
    if (s.slots i).isSome then (.busy,s)
    else if s.latest ≥ limit then (.overflow,s)
    else (.issued,{s with latest:=s.latest+1,slots:=put s.slots i (some ⟨s.page,s.latest+1⟩)})
  | .complete i => (finish (view s i),{s with slots:=put s.slots i none})

def reduce (s : Abstract k) : Command k → Result × Abstract k
  | .navigate => (.moved,fun i => (s i).map fun m => {m with currentPage:=false})
  | .draw i =>
    if (s i).isSome then (.busy,s)
    else (.issued,put (fun j => (s j).map fun m => {m with latestDraw:=false}) i (some ⟨true,true⟩))
  | .complete i => (finish (s i),put s i none)

theorem paired_step (s : State k) (limit : Nat) (good : valid s)
    (p : s.page < limit) (t : s.latest < limit) (op : Command k) :
    ((run limit s op).1,view (run limit s op).2) = reduce (view s) op := by
  cases op with
  | navigate =>
    simp only [run, Nat.not_le_of_lt p, if_false, reduce, Prod.mk.injEq, true_and]
    funext i
    cases h : s.slots i with
    | none => simp [view,h]
    | some r => simpa [view,h] using page_bump s.page s.latest r (good i r h).1
  | complete i =>
    simp only [run,reduce,Prod.mk.injEq,true_and]
    funext j
    by_cases e : j=i <;> simp [view,put,e]
  | draw i =>
    cases h : s.slots i with
    | some r => simp [run,reduce,view,h]
    | none =>
      simp only [run, h, Option.isSome_none, Bool.false_eq_true, if_false, Nat.not_le_of_lt t,
        reduce, show (view s i).isSome = false by simp [view,h], Prod.mk.injEq,true_and]
      funext j
      by_cases e : j=i
      · simp [view,put,e,mark]
      · cases hj : s.slots j with
        | none => simp [view,put,e,hj]
        | some r =>
          simpa [view,put,e,hj] using ticket_bump s.page s.latest r (good j r hj).2

theorem valid_step (s : State k) (limit : Nat) (good : valid s) (op : Command k) :
    valid (run limit s op).2 := by
  cases op with
  | navigate =>
    simp only [run]
    split
    · exact good
    · intro j r h
      have old := good j r h
      exact ⟨Nat.le_trans old.1 (Nat.le_succ _),old.2⟩
  | draw i =>
    simp only [run]
    split
    · exact good
    split
    · exact good
    intro j r h
    change put s.slots i (some ⟨s.page,s.latest+1⟩) j = some r at h
    by_cases e : j=i
    · simp [put,e] at h
      subst r
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · simp [put,e] at h
      have old := good j r h
      exact ⟨old.1,Nat.le_trans old.2 (Nat.le_succ _)⟩
  | complete i =>
    intro j r h
    change put s.slots i none j = some r at h
    by_cases e : j=i
    · simp [put,e] at h
    · exact good j r (by simpa [put,e] using h)

theorem counters (s : State k) (limit : Nat) (op : Command k) :
    (run limit s op).2.page ≤ s.page+1 ∧ (run limit s op).2.latest ≤ s.latest+1 := by
  cases op with
  | navigate =>
    simp only [run]
    split
    · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    · exact ⟨Nat.le_refl _,Nat.le_succ _⟩
  | draw i =>
    simp only [run]
    split
    · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    split
    · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  | complete i => exact ⟨Nat.le_succ _,Nat.le_succ _⟩

def word (step : X → A → Result × X) (s : X) : List A → List Result × X
  | [] => ([],s)
  | a::as =>
    let r := step s a
    let tail := word step r.2 as
    (r.1::tail.1,tail.2)

theorem paired_trace (limit : Nat) (s : State k) (ops : List (Command k))
    (good : valid s) (safePage : s.page+ops.length≤limit)
    (safeTicket : s.latest+ops.length≤limit) :
    ((word (run limit) s ops).1,view (word (run limit) s ops).2) = word reduce (view s) ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons a rest ih =>
    change s.page+(rest.length+1)≤limit at safePage
    change s.latest+(rest.length+1)≤limit at safeTicket
    have head := paired_step s limit good (by omega) (by omega) a
    have cs := counters s limit a
    have tail := ih (run limit s a).2 (valid_step s limit good a) (by omega) (by omega)
    simp only [word, ← head]
    exact congrArg (fun p : List Result × Abstract k => ((run limit s a).1::p.1,p.2)) tail

theorem paired_shortest (limit depth n : Nat) (s : State k) (good : valid s)
    (safePage : s.page+depth≤limit) (safeTicket : s.latest+depth≤limit)
    (bad : List Result × Abstract k → Prop) :
    shortest (fun k' => k'≤depth ∧ ∃ ops : List (Command k), ops.length=k' ∧
      bad ((word (run limit) s ops).1,view (word (run limit) s ops).2)) n ↔
    shortest (fun k' => k'≤depth ∧ ∃ ops : List (Command k), ops.length=k' ∧
      bad (word reduce (view s) ops)) n := by
  apply shortest_iff
  intro k'
  constructor <;> rintro ⟨h,ops,len,viol⟩
  · rw [paired_trace limit s ops good (by omega) (by omega)] at viol
    exact ⟨h,ops,len,viol⟩
  · refine ⟨h,ops,len,?_⟩
    rw [paired_trace limit s ops good (by omega) (by omega)]
    exact viol

end Generation

/-! ## 4. Representatives preserve bounded reachability and shortest witnesses -/

theorem representatives (step : S → A → O → S → Prop) (keep : S → A → Prop)
    (cover : ∀ {s a o t}, step s a o t → ∃ b, keep s b ∧ step s b o t)
    (s : S) (ops : List A) (out : List O) (last : S) (h : Runs step s ops out last) :
    ∃ reps, reps.length = ops.length ∧
      Runs (fun x a o y => keep x a ∧ step x a o y) s reps out last := by
  induction h with
  | nil s => exact ⟨[],rfl,.nil s⟩
  | cons edge rest ih =>
    obtain ⟨b,hb,hs⟩ := cover edge
    obtain ⟨reps,len,run⟩ := ih
    exact ⟨b::reps, by simp [len], .cons ⟨hb,hs⟩ run⟩

theorem representative_shortest (step : S → A → O → S → Prop) (keep : S → A → Prop)
    (cover : ∀ {s a o t}, step s a o t → ∃ b, keep s b ∧ step s b o t)
    (start : S) (bad : List O → S → Prop) (depth n : Nat) :
    shortest (fun k => k≤depth ∧ ∃ ops out last, ops.length=k ∧ Runs step start ops out last ∧ bad out last) n ↔
    shortest (fun k => k≤depth ∧ ∃ ops out last, ops.length=k ∧
      Runs (fun x a o y => keep x a ∧ step x a o y) start ops out last ∧ bad out last) n := by
  apply shortest_iff
  intro k
  constructor
  · rintro ⟨cut,ops,out,last,len,run,violation⟩
    obtain ⟨reps,h,b⟩ := representatives step keep cover start ops out last run
    exact ⟨cut,reps,out,last,h.trans len,b,violation⟩
  · rintro ⟨cut,ops,out,last,len,run,violation⟩
    refine ⟨cut,ops,out,last,len,?_,violation⟩
    clear len violation
    induction run with
    | nil s => exact .nil s
    | cons edge _ ih => exact .cons edge.2 ih

/-- A constructive representative for an integer rectangle intersected
    with a closed interval constraint on x+y. -/
theorem integer_representative (xl xh yl yh sl sh : Int)
    (xok : xl≤xh) (yok : yl≤yh)
    (intersect : max sl (xl+yl) ≤ min sh (xh+yh)) :
    ∃ x y : Int, xl≤x ∧ x≤xh ∧ yl≤y ∧ y≤yh ∧ sl≤x+y ∧ x+y≤sh := by
  let total := max sl (xl+yl)
  let x := max xl (total-yh)
  refine ⟨x,total-x,?_⟩
  dsimp [x,total] at *
  omega

/-! ## 5. Weighted loop summaries and exact operation counts -/

theorem runs_append (step : S → A → O → S → Prop)
    (left : Runs step s as os t) (right : Runs step t bs ps u) :
    Runs step s (as++bs) (os++ps) u := by
  induction left with
  | nil s => exact right
  | cons head _ ih => exact .cons head (ih right)

inductive WeightedRuns (edge : S → Nat → List O → S → Prop) :
    S → Nat → List O → S → Prop
  | nil (s) : WeightedRuns edge s 0 [] s
  | cons : edge s a os t → WeightedRuns edge t b ps u →
      WeightedRuns edge s (a+b) (os++ps) u

theorem weighted_expand (step : S → A → O → S → Prop) (edge : S → Nat → List O → S → Prop)
    (sound : ∀ {s k os t}, edge s k os t → ∃ ops, ops.length=k ∧ Runs step s ops os t)
    (h : WeightedRuns edge s k os t) :
    ∃ ops, ops.length=k ∧ Runs step s ops os t := by
  induction h with
  | nil s => exact ⟨[],rfl,.nil s⟩
  | cons e _ ih =>
    obtain ⟨left,eq,leftRun⟩ := sound e
    obtain ⟨right,eq',rightRun⟩ := ih
    exact ⟨left++right,by simp [eq,eq'],runs_append step leftRun rightRun⟩

theorem weighted_lift (step : S → A → O → S → Prop) (edge : S → Nat → List O → S → Prop)
    (complete : ∀ {s a o t}, step s a o t → edge s 1 [o] t)
    (h : Runs step s ops os t) : WeightedRuns edge s ops.length os t := by
  induction h with
  | nil s => exact .nil s
  | cons e _ ih =>
    simpa [Nat.add_comm] using (WeightedRuns.cons (complete e) ih)

theorem weighted_shortest (step : S → A → O → S → Prop) (edge : S → Nat → List O → S → Prop)
    (sound : ∀ {s k os t}, edge s k os t → ∃ ops, ops.length=k ∧ Runs step s ops os t)
    (complete : ∀ {s a o t}, step s a o t → edge s 1 [o] t)
    (start : S) (bad : List O → S → Prop) (n : Nat) :
    shortest (fun k => ∃ ops os t, ops.length=k ∧ Runs step start ops os t ∧ bad os t) n ↔
    shortest (fun k => ∃ os t, WeightedRuns edge start k os t ∧ bad os t) n := by
  apply shortest_iff
  intro k
  constructor
  · rintro ⟨ops,os,t,rfl,h,b⟩
    exact ⟨os,t,weighted_lift step edge complete h,b⟩
  · rintro ⟨os,t,h,b⟩
    obtain ⟨ops,len,h⟩ := weighted_expand step edge sound h
    exact ⟨ops,os,t,len,h,b⟩

/-- Singleton edges may be removed if each nonempty concrete run has an
    available macro prefix and a strictly shorter concrete suffix. -/
theorem weighted_lift_blocks (step : S → A → O → S → Prop)
    (edge : S → Nat → List O → S → Prop)
    (split : ∀ {s op ops os t}, Runs step s (op::ops) os t →
      ∃ front middle rest out1 out2,
        edge s front out1 middle ∧ Runs step middle rest out2 t ∧
        front + rest.length = (op::ops).length ∧ rest.length < (op::ops).length ∧
        os = out1 ++ out2)
    (size : Nat) (s t : S) (ops : List A) (os : List O)
    (len : ops.length = size) (h : Runs step s ops os t) :
    WeightedRuns edge s size os t := by
  induction size using Nat.strongRecOn generalizing s t ops os with
  | ind size ih =>
    cases ops with
    | nil =>
      cases h
      simp at len
      subst size
      exact .nil s
    | cons op ops =>
      obtain ⟨front,middle,rest,out1,out2,e,r,eq,less,obs⟩ := split h
      have tail := ih rest.length (by omega) middle t rest out2 rfl r
      rw [obs, ← len, ← eq]
      exact .cons e tail

theorem weighted_shortest_blocks (step : S → A → O → S → Prop)
    (edge : S → Nat → List O → S → Prop)
    (sound : ∀ {s k os t}, edge s k os t → ∃ ops, ops.length=k ∧ Runs step s ops os t)
    (split : ∀ {s op ops os t}, Runs step s (op::ops) os t →
      ∃ front middle rest out1 out2,
        edge s front out1 middle ∧ Runs step middle rest out2 t ∧
        front + rest.length = (op::ops).length ∧ rest.length < (op::ops).length ∧ os = out1++out2)
    (start : S) (bad : List O → S → Prop) (n : Nat) :
    shortest (fun k => ∃ ops os t, ops.length=k ∧ Runs step start ops os t ∧ bad os t) n ↔
    shortest (fun k => ∃ os t, WeightedRuns edge start k os t ∧ bad os t) n := by
  apply shortest_iff
  intro k
  constructor
  · rintro ⟨ops,os,t,len,h,b⟩
    exact ⟨os,t,weighted_lift_blocks step edge split k start t ops os len h,b⟩
  · rintro ⟨os,t,h,b⟩
    obtain ⟨ops,len,h⟩ := weighted_expand step edge sound h
    exact ⟨ops,os,t,len,h,b⟩

def repeatAdd (delta : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => repeatAdd delta k (x+delta)

theorem affine_summary (delta k x : Nat) : repeatAdd delta k x = x + k*delta := by
  induction k generalizing x with
  | zero => simp [repeatAdd]
  | succ k ih =>
    rw [repeatAdd,ih,Nat.succ_mul]
    omega

theorem affine_no_crossing (x delta k limit : Nat) (strict : x+k*delta<limit) :
    ∀ j ≤ k, repeatAdd delta j x < limit := by
  intro j hj
  rw [affine_summary]
  have le := Nat.mul_le_mul_right delta hj
  omega

end SML.Verification
#print axioms SML.Verification.audit_equiv
#print axioms SML.Verification.same_relative_times
#print axioms SML.Verification.Generation.paired_trace
#print axioms SML.Verification.representative_shortest
#print axioms SML.Verification.weighted_shortest

#print axioms SML.Verification.expiry_order_shift
#print axioms SML.Verification.Generation.paired_shortest
#print axioms SML.Verification.weighted_lift_blocks

#print axioms SML.Verification.delay_rep_order
#print axioms SML.Verification.weighted_shortest_blocks
