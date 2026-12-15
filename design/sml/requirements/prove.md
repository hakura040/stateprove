# ProveRun Requirements

Requirements for the single-model proof lifecycle, mapped to `packages/core/src/orchestrator.cjs` and `packages/core/src/prove-run-machine.cjs`.

## PROVE-1: Support Gate
- Before searching, the orchestrator checks whether the model can be encoded as SMT formulas (`START(supported)`).
- If `supported == false`, the run terminates immediately in `NotSupported` without invoking the solver.
- If `supported == true`, the run enters `Running.Searching`.

## PROVE-2: Inductive Invariant Certification and Overflow Bounding
- When the solver finds a candidate inductive invariant (`INVARIANT`), the run enters `Running.Certifying` and independently re-verifies all three proof obligations (`init`, `step`, `safe`).
- Only when `init AND step AND safe` all hold (`CERTIFIED`) does `certified` become `true` and the run enter `Running.Bounding`.
- If any check fails, the run terminates in `NotCertified` (never `Proved`).
- In `Running.Bounding`, integer overflow bounds are checked (`BOUNDED(all)`), recording `overflowNone = all` and finishing in `Proved`.

## PROVE-3: Counterexample Replay Confirmation
- When the solver reports a failure (`TRACE(found)`):
  - If `found == true`, the run enters `Running.Replaying` and replays the trace on the V53 operational engine (`REPLAYED(failed)`).
  - Only when `failed == true` does `replayed` become `true` and the run terminate in `Fails`.
  - If the engine does not reproduce the failure (`failed == false`), the run terminates in `NotConfirmed`.
  - If `found == false` (no witness within depth), the run terminates in `BeyondDepth`.

## PROVE-4: Budget Limits and Unexpected Errors
- Reaching a time/step budget during `Running.Searching` or `Running.Certifying` (`BUDGET`) terminates in `Unknown`.
- Any unexpected runtime exception while in `Running` (`ERROR`) transitions to `Failed`.
- `Proved` and `Fails` are mutually exclusive (`certified AND NOT replayed` vs `replayed AND NOT certified`).
