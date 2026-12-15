# WorkerPortfolio Requirements

Requirements for the browser/worker portfolio orchestration lifecycle (`design/sml/model/WorkerPortfolio.dpp`), mapped to `packages/core/src/worker-portfolio.cjs` and `packages/core/src/worker-portfolio-machine.cjs`.

## PORTFOLIO-1: Launch Modes
- Starting in sequential mode (`START(hasAux: false)`) enters `Running.PrimaryOnly` with `auxActive = false` and `bmcActive = false`.
- Starting in parallel mode (`START(hasAux: true)`) enters `Running.Parallel` with `auxActive = true` and `bmcActive = false`.
- While in `Running.Parallel`, a delayed BMC worker may be spawned (`SPAWN_BMC`), setting `bmcActive = true`.

## PORTFOLIO-2: Early Termination on Phase 1 Proof
- When the primary IC3ia worker proves Phase 1 safety (`PHASE1_PROVED`) while in `Running.Parallel`, all auxiliary workers (`concrete`, `bmc`) MUST be terminated immediately (`auxActive = false`, `bmcActive = false`) and the portfolio enters `Running.OverflowOnly`.
- In `Running.PrimaryOnly` or `Running.OverflowOnly`, `auxActive` and `bmcActive` are always `false`.

## PORTFOLIO-3: Settlement, Cancellation, and Failure
- When the primary worker finishes (`PRIMARY_RESULT`) from any `Running` substate, all auxiliary workers are stopped, `settled = true`, and the portfolio enters `Settled`.
- When an auxiliary worker (`concrete` or `bmc`) finds a confirmed counterexample (`AUX_FAILS`) while in `Running.Parallel`, the primary and auxiliary workers are stopped, `settled = true`, and the portfolio enters `Settled`.
- When an auxiliary worker finishes without `FAILS` (`AUX_DONE(isBmc)`), only its own active flag is cleared and the primary worker continues.
- User cancellation (`CANCEL`) enters `Cancelled` and stops all workers; primary worker error (`ERROR`) enters `Failed` and stops all workers.
- From any terminal state (`Settled`, `Cancelled`, `Failed`), `RESET` returns to `Idle` with `settled = false`, `auxActive = false`, `bmcActive = false`.
