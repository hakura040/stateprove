# WorkerPortfolio

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#workerportfolio) · [Adapter](../../../packages/core/src/worker-portfolio.cjs) · [Generated](../../../packages/core/src/worker-portfolio-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 18 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 8/8 | 14/14 | 8/8 | 100% | 100% |

## 実行例 / Sequence

[Test: parallel-spawn-bmc-aux-done-phase1-then-settle](../tests/WorkerPortfolio.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as WorkerPortfolio
  A->>M: START (hasAux=true)
  M-->>A: Running.Parallel / OK
  A->>M: SPAWN_BMC
  M-->>A: Running.Parallel / OK
  A->>M: AUX_DONE (isBmc=false)
  M-->>A: Running.Parallel / OK
  A->>M: AUX_DONE (isBmc=true)
  M-->>A: Running.Parallel / OK
  A->>M: PHASE1_PROVED
  M-->>A: Running.OverflowOnly / OK
  A->>M: PRIMARY_RESULT
  M-->>A: Settled / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Idle` | `NOT auxActive AND NOT bmcActive AND NOT settled` | [L19](../model/WorkerPortfolio.dpp#L19) |
| `Running` | `NOT settled` | [L22](../model/WorkerPortfolio.dpp#L22) |
| `Running.PrimaryOnly` | `NOT auxActive AND NOT bmcActive` | [L23](../model/WorkerPortfolio.dpp#L23) |
| `Running.OverflowOnly` | `NOT auxActive AND NOT bmcActive` | [L25](../model/WorkerPortfolio.dpp#L25) |
| `Settled` | `settled AND NOT auxActive AND NOT bmcActive` | [L27](../model/WorkerPortfolio.dpp#L27) |
| `Cancelled` | `NOT settled AND NOT auxActive AND NOT bmcActive` | [L28](../model/WorkerPortfolio.dpp#L28) |
| `Failed` | `NOT settled AND NOT auxActive AND NOT bmcActive` | [L29](../model/WorkerPortfolio.dpp#L29) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| StartSequential | `Idle` | `START` | `NOT hasAux` | — | `Running.PrimaryOnly` | [L31](../model/WorkerPortfolio.dpp#L31) |
| StartParallel | `Idle` | `START` | `hasAux` | `{ auxActive = true; }` | `Running.Parallel` | [L34](../model/WorkerPortfolio.dpp#L34) |
| SpawnBmc | `Running.Parallel` | `SPAWN_BMC` | — | `{ bmcActive = true; }` | `internal` | [L38](../model/WorkerPortfolio.dpp#L38) |
| Phase1Primary | `Running.PrimaryOnly` | `PHASE1_PROVED` | — | — | `Running.OverflowOnly` | [L41](../model/WorkerPortfolio.dpp#L41) |
| Phase1Parallel | `Running.Parallel` | `PHASE1_PROVED` | — | `{ auxActive = false; bmcActive = false; }` | `Running.OverflowOnly` | [L42](../model/WorkerPortfolio.dpp#L42) |
| AuxConcreteDone | `Running.Parallel` | `AUX_DONE` | `NOT isBmc` | `{ auxActive = false; }` | `internal` | [L45](../model/WorkerPortfolio.dpp#L45) |
| AuxBmcDone | `Running.Parallel` | `AUX_DONE` | `isBmc` | `{ bmcActive = false; }` | `internal` | [L49](../model/WorkerPortfolio.dpp#L49) |
| AuxFails | `Running.Parallel` | `AUX_FAILS` | — | `{ auxActive = false; bmcActive = false; settled = true; }` | `Settled` | [L53](../model/WorkerPortfolio.dpp#L53) |
| PrimaryResult | `Running` | `PRIMARY_RESULT` | — | `{ auxActive = false; bmcActive = false; settled = true; }` | `Settled` | [L56](../model/WorkerPortfolio.dpp#L56) |
| Cancel | `Running` | `CANCEL` | — | `{ auxActive = false; bmcActive = false; }` | `Cancelled` | [L59](../model/WorkerPortfolio.dpp#L59) |
| Fail | `Running` | `ERROR` | — | `{ auxActive = false; bmcActive = false; }` | `Failed` | [L62](../model/WorkerPortfolio.dpp#L62) |
| ResetSettled | `Settled` | `RESET` | — | `{ settled = false; }` | `Idle` | [L65](../model/WorkerPortfolio.dpp#L65) |
| ResetCancelled | `Cancelled` | `RESET` | — | — | `Idle` | [L68](../model/WorkerPortfolio.dpp#L68) |
| ResetFailed | `Failed` | `RESET` | — | — | `Idle` | [L69](../model/WorkerPortfolio.dpp#L69) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var auxActive: bool = false;` | Concrete auxiliary worker is currently active | [L4](../model/WorkerPortfolio.dpp#L4) |
| `var bmcActive: bool = false;` | Delayed BMC worker is currently active | [L5](../model/WorkerPortfolio.dpp#L5) |
| `var settled: bool = false;` | Final verification result has been delivered | [L6](../model/WorkerPortfolio.dpp#L6) |
| `event START(hasAux: bool);` | Start verification portfolio (hasAux selects parallel vs sequential) | [L8](../model/WorkerPortfolio.dpp#L8) |
| `event SPAWN_BMC;` | Spawn delayed BMC auxiliary worker | [L9](../model/WorkerPortfolio.dpp#L9) |
| `event PHASE1_PROVED;` | Primary IC3ia worker proved Phase 1 safety | [L10](../model/WorkerPortfolio.dpp#L10) |
| `event PRIMARY_RESULT;` | Primary worker completed with final result | [L11](../model/WorkerPortfolio.dpp#L11) |
| `event AUX_FAILS;` | Auxiliary worker confirmed a FAILS counterexample | [L12](../model/WorkerPortfolio.dpp#L12) |
| `event AUX_DONE(isBmc: bool);` | Auxiliary worker finished without FAILS (isBmc) | [L13](../model/WorkerPortfolio.dpp#L13) |
| `event CANCEL;` | User cancelled verification run | [L14](../model/WorkerPortfolio.dpp#L14) |
| `event ERROR;` | Primary worker threw an unexpected error | [L15](../model/WorkerPortfolio.dpp#L15) |
| `event RESET;` | Reset terminal portfolio back to Idle | [L16](../model/WorkerPortfolio.dpp#L16) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Settled` | `PRIMARY_RESULT` | EVENT_UNHANDLED | parallel-aux-fails-preempts-primary |
| `Idle` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `AUX_FAILS` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `CANCEL` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `ERROR` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `PHASE1_PROVED` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `PRIMARY_RESULT` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `RESET` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-idle |
| `Running.PrimaryOnly` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-running-primaryonly |
| `Running.PrimaryOnly` | `AUX_FAILS` | EVENT_UNHANDLED | reject-running-primaryonly |
| `Running.PrimaryOnly` | `RESET` | EVENT_UNHANDLED | reject-running-primaryonly |
| `Running.PrimaryOnly` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-running-primaryonly |
| `Running.PrimaryOnly` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-running-primaryonly |
| `Running.Parallel` | `RESET` | EVENT_UNHANDLED | reject-running-parallel |
| `Running.Parallel` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-running-parallel |
| `Running.OverflowOnly` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Running.OverflowOnly` | `AUX_FAILS` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Running.OverflowOnly` | `PHASE1_PROVED` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Running.OverflowOnly` | `RESET` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Running.OverflowOnly` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Running.OverflowOnly` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-running-overflowonly |
| `Settled` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `AUX_FAILS` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `CANCEL` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `ERROR` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `PHASE1_PROVED` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `PRIMARY_RESULT` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-settled |
| `Settled` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-settled |
| `Cancelled` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `AUX_FAILS` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `CANCEL` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `ERROR` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `PHASE1_PROVED` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `PRIMARY_RESULT` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-cancelled |
| `Failed` | `AUX_DONE (isBmc=true)` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `AUX_FAILS` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `CANCEL` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `ERROR` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `PHASE1_PROVED` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `PRIMARY_RESULT` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `SPAWN_BMC` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `START (hasAux=true)` | EVENT_UNHANDLED | reject-failed |

## 要求とテスト / Traceability

[Cases](../tests/WorkerPortfolio.tests.json) · [Origins](../tests/WorkerPortfolio.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [PORTFOLIO-2](../requirements/portfolio.md#portfolio-2-early-termination-on-phase-1-proof) | StartSequential → Phase1Primary → PrimaryResult → ResetSettled | sequential-phase1-then-settle-and-reset |
| [PORTFOLIO-2](../requirements/portfolio.md#portfolio-2-early-termination-on-phase-1-proof) | StartParallel → SpawnBmc → AuxConcreteDone → AuxBmcDone → Phase1Parallel → PrimaryResult | parallel-spawn-bmc-aux-done-phase1-then-settle |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartParallel → SpawnBmc → AuxFails | parallel-aux-fails-preempts-primary |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartParallel → Cancel → ResetCancelled | cancel-and-reset |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Fail → ResetFailed | error-and-reset |
| [PORTFOLIO-1](../requirements/portfolio.md#portfolio-1-launch-modes) | — | reject-idle |
| [PORTFOLIO-1](../requirements/portfolio.md#portfolio-1-launch-modes) | StartSequential | reject-running-primaryonly |
| [PORTFOLIO-1](../requirements/portfolio.md#portfolio-1-launch-modes) | StartParallel | reject-running-parallel |
| [PORTFOLIO-2](../requirements/portfolio.md#portfolio-2-early-termination-on-phase-1-proof) | StartSequential → Phase1Primary | reject-running-overflowonly |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Phase1Primary → PrimaryResult | reject-settled |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartParallel → Cancel | reject-cancelled |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Fail | reject-failed |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Phase1Primary → Cancel | handle-running-overflowonly-cancel |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Phase1Primary → Fail | handle-running-overflowonly-error |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartParallel → Fail | handle-running-parallel-error |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartParallel → PrimaryResult | handle-running-parallel-primary_result |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → Cancel | handle-running-primaryonly-cancel |
| [PORTFOLIO-3](../requirements/portfolio.md#portfolio-3-settlement-cancellation-and-failure) | StartSequential → PrimaryResult | handle-running-primaryonly-primary_result |
