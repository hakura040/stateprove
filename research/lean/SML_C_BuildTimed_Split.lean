/-
  SML_C_BuildTimed_Split.lean (C-22, OP-89 into buildTimed / OP-120)
  Lean 4.19.0 core (no Mathlib, 0 sorry, standard 3 axioms only).

  Formalizes the exact composition and clock-headroom theorems underlying the
  per-event `buildTimed` template for `source/adapters/lean-certificate.cjs`:
    1. Per-event inductive composition (`per_event_reach_iff`, `per_event_noerr_iff`):
       Decomposing `inv_reach` and `no_error` into one lemma per event constructor
       is logically equivalent to the monolithic proofs, while isolating each
       event's resolver unfolding and heartbeat budget.
    2. Timer-start `chkI` & `noPastCheck` elimination (`timer_start_chkI_ok`,
       `timer_start_noPast_ok`, `timer_start_headroom_necessary`):
       - When an event starts a timer of duration `D ≥ 0` under clock headroom
         `-MAXI ≤ t + D ∧ t + D ≤ MAXI`, both `chkI (t + D) = some (t + D)` and
         `t ≤ t + D` (no-past-timer check) hold unconditionally.
       - Conversely, when `D > 0` and `t = MAXI`, `chkI (t + D) = none`, proving
         that `Admitted s e := True` is mathematically refutable whenever an event
         starts a positive-duration timer.
       - When `D = 0` (`DueNow` / OP-115), `-MAXI ≤ t ∧ t ≤ MAXI` already implies
         headroom, explaining why `DueNow` succeeded while positive-duration
         models (`Ack`, `AckOnce`, `FileScan`, `CopyButton`, `Settle`) failed.
    3. Multi-duration headroom (`timer_starts_max_headroom`):
       For any finite list of non-negative durations `ds`, a single upper bound
       `t + maxDur ds ≤ MAXI` (together with `-MAXI ≤ t`) guarantees `chkI (t + d)`
       succeeds for every `d ∈ ds`.
-/

namespace SML_C_BuildTimed_Split

/-! ## 1. Per-Event Lemma Composition for `buildTimed` -/

section Composition

variable {S Ev : Type}

/-- Reachability matching `lean-gen.cjs`'s `Reachable` inductive relation. -/
inductive Reachable (init : S → Prop) (step : S → Ev → S → Prop) : S → Prop where
  | init {s : S} : init s → Reachable init step s
  | step {s t : S} {e : Ev} : Reachable init step s → step s e t → Reachable init step t

/-- Per-event preservation hypothesis (`step_ev_<e>`). -/
def PerEventStep (step : S → Ev → S → Prop) (Inv : S → Prop) : Prop :=
  ∀ e : Ev, ∀ s t : S, Inv s → step s e t → Inv t

/-- Theorem 1a (`per_event_inv_reach`):
    If `init` implies `Inv` and every event lemma `step_ev_e` preserves `Inv`,
    then every reachable state satisfies `Inv`. -/
theorem per_event_inv_reach
    (init : S → Prop) (step : S → Ev → S → Prop) (Inv : S → Prop)
    (hinit : ∀ s, init s → Inv s)
    (hstep : PerEventStep step Inv) :
    ∀ s, Reachable init step s → Inv s := by
  intro s hr
  induction hr with
  | init hi => exact hinit _ hi
  | step _ hs ih => exact hstep _ _ _ ih hs

/-- Theorem 1b (`per_event_step_iff`):
    Per-event preservation is strictly equivalent to monolithic step preservation. -/
theorem per_event_step_iff (step : S → Ev → S → Prop) (Inv : S → Prop) :
    PerEventStep step Inv ↔ (∀ s t e, Inv s → step s e t → Inv t) := by
  constructor
  · intro h s t e hi hs
    exact h e s t hi hs
  · intro h e s t hi hs
    exact h s t e hi hs

/-- Per-event error-exclusion hypothesis (`noerr_ev_<e>`). -/
def PerEventNoErr (stepR : S → Ev → Option (Option S))
    (Inv : S → Prop) (Admitted : S → Ev → Prop) : Prop :=
  ∀ e : Ev, ∀ s : S, Inv s → Admitted s e → stepR s e ≠ none

/-- Theorem 1c (`per_event_no_error`):
    Combining `per_event_inv_reach` with per-event error exclusion yields
    global `no_error` on all reachable states and admitted events. -/
theorem per_event_no_error
    (init : S → Prop) (step : S → Ev → S → Prop)
    (stepR : S → Ev → Option (Option S))
    (Inv : S → Prop) (Admitted : S → Ev → Prop)
    (hinit : ∀ s, init s → Inv s)
    (hstep : PerEventStep step Inv)
    (hnoerr : PerEventNoErr stepR Inv Admitted) :
    ∀ s, Reachable init step s → ∀ e, Admitted s e → stepR s e ≠ none := by
  intro s hr e hadm
  exact hnoerr e s (per_event_inv_reach init step Inv hinit hstep s hr) hadm

/-- Theorem 1d (`per_event_noerr_iff`):
    Per-event error exclusion is strictly equivalent to monolithic error exclusion. -/
theorem per_event_noerr_iff (stepR : S → Ev → Option (Option S))
    (Inv : S → Prop) (Admitted : S → Ev → Prop) :
    PerEventNoErr stepR Inv Admitted ↔
    (∀ s, Inv s → ∀ e, Admitted s e → stepR s e ≠ none) := by
  constructor
  · intro h s hi e ha
    exact h e s hi ha
  · intro h e s hi ha
    exact h s hi e ha

end Composition

/-! ## 2. Safe-Integer Clock Check (`chkI`) and Timer-Start Headroom -/

/-- IEEE-754 safe integer bound used by V53 and `lean-gen.cjs`. -/
def MAXI : Int := 9007199254740991

/-- Exact `chkI` definition emitted by `lean-gen.cjs`. -/
def chkI (x : Int) : Option Int :=
  if -MAXI ≤ x ∧ x ≤ MAXI then some x else none

/-- Theorem 2a (`timer_start_chkI_ok`):
    Under clock headroom `-MAXI ≤ t + D ∧ t + D ≤ MAXI`, `chkI (t + D)`
    reduces to `some (t + D)`. -/
theorem timer_start_chkI_ok (t D : Int)
    (h : -MAXI ≤ t + D ∧ t + D ≤ MAXI) :
    chkI (t + D) = some (t + D) := by
  simp [chkI, h]

/-- Theorem 2b (`timer_start_noPast_ok`):
    For any non-negative duration `D ≥ 0`, the new deadline `t + D` is never
    in the past (`t ≤ t + D`), so `noPastCheck` holds on the started timer. -/
theorem timer_start_noPast_ok (t D : Int) (hD : 0 ≤ D) :
    t ≤ t + D := by
  omega

/-- Theorem 2c (`timer_start_headroom_necessary`):
    For any strictly positive duration `D > 0`, starting a timer at `t = MAXI`
    genuinely overflows `chkI` (`chkI (MAXI + D) = none`).
    Hence `Admitted s e := True` is refutable whenever `e` starts a timer with `D > 0`. -/
theorem timer_start_headroom_necessary (D : Int) (hD : 0 < D) :
    chkI (MAXI + D) = none := by
  unfold chkI MAXI
  have hgt : ¬ (-9007199254740991 ≤ 9007199254740991 + D ∧
                 9007199254740991 + D ≤ 9007199254740991) := by omega
  simp [hgt]

/-- Theorem 2d (`timer_start_zero_needs_no_extra_headroom`):
    For `D = 0` (`DueNow` / OP-115), the clock invariant `-MAXI ≤ t ∧ t ≤ MAXI`
    already implies `chkI (t + 0) = some t`. -/
theorem timer_start_zero_needs_no_extra_headroom (t : Int)
    (hfit : -MAXI ≤ t ∧ t ≤ MAXI) :
    chkI (t + 0) = some t := by
  simp [chkI, hfit]

/-! ## 3. Multi-Duration Max-Headroom Summary -/

/-- Maximum duration in a list of non-negative timer durations (0 if empty). -/
def maxDur : List Int → Int
  | [] => 0
  | d :: ds => if d ≥ maxDur ds then d else maxDur ds

theorem maxDur_nonneg (ds : List Int) : 0 ≤ maxDur ds := by
  induction ds with
  | nil => simp [maxDur]
  | cons d rest ih =>
      unfold maxDur
      split <;> omega

theorem mem_le_maxDur {d : Int} {ds : List Int} (h : d ∈ ds) : d ≤ maxDur ds := by
  induction ds with
  | nil => cases h
  | cons x rest ih =>
      unfold maxDur
      cases h with
      | head => split <;> omega
      | tail _ hmem =>
          have hle := ih hmem
          split <;> omega

/-- Theorem 3 (`timer_starts_max_headroom`):
    If `-MAXI ≤ t` and `t + maxDur ds ≤ MAXI`, then for EVERY non-negative
    duration `d ∈ ds`, `chkI (t + d) = some (t + d)` and `t ≤ t + d`. -/
theorem timer_starts_max_headroom (t : Int) (ds : List Int)
    (hnonneg : ∀ d ∈ ds, 0 ≤ d)
    (hlo : -MAXI ≤ t)
    (hhi : t + maxDur ds ≤ MAXI) :
    ∀ d ∈ ds, chkI (t + d) = some (t + d) ∧ t ≤ t + d := by
  intro d hmem
  have hd0 : 0 ≤ d := hnonneg d hmem
  have hdmax : d ≤ maxDur ds := mem_le_maxDur hmem
  refine ⟨timer_start_chkI_ok t d ⟨by omega, by omega⟩, by omega⟩

end SML_C_BuildTimed_Split
