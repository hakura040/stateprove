# VsCodeVerify

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#vscodeverify) · [Adapter](../../../editors/vscode-stateprove/extension.js) · [Generated](../../../editors/vscode-stateprove/vscode-verify-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 10 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 6/6 | 5/5 | 0/0 | 100% | 100% |

## 実行例 / Sequence

[Test: spawn-error-settles-errored](../tests/VsCodeVerify.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as VsCodeVerify
  A->>M: SPAWN
  M-->>A: Running / OK
  A->>M: ERROR
  M-->>A: Errored / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Idle` | `NOT settled AND NOT cancelled AND NOT timedOut` | [L15](../model/VsCodeVerify.dpp#L15) |
| `Running` | `NOT settled AND NOT cancelled AND NOT timedOut` | [L16](../model/VsCodeVerify.dpp#L16) |
| `Completed` | `settled AND NOT cancelled AND NOT timedOut` | [L17](../model/VsCodeVerify.dpp#L17) |
| `TimedOut` | `settled AND timedOut AND NOT cancelled` | [L18](../model/VsCodeVerify.dpp#L18) |
| `Cancelled` | `settled AND cancelled AND NOT timedOut` | [L19](../model/VsCodeVerify.dpp#L19) |
| `Errored` | `settled AND NOT cancelled AND NOT timedOut` | [L20](../model/VsCodeVerify.dpp#L20) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Spawn | `Idle` | `SPAWN` | — | — | `Running` | [L22](../model/VsCodeVerify.dpp#L22) |
| Complete | `Running` | `CLOSE` | — | `{ settled = true; }` | `Completed` | [L23](../model/VsCodeVerify.dpp#L23) |
| Timeout | `Running` | `TIMEOUT` | — | `{ settled = true; timedOut = true; }` | `TimedOut` | [L26](../model/VsCodeVerify.dpp#L26) |
| Cancel | `Running` | `CANCEL` | — | `{ settled = true; cancelled = true; }` | `Cancelled` | [L29](../model/VsCodeVerify.dpp#L29) |
| Fail | `Running` | `ERROR` | — | `{ settled = true; }` | `Errored` | [L32](../model/VsCodeVerify.dpp#L32) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var settled: bool = false;` | Promise has been resolved exactly once | [L4](../model/VsCodeVerify.dpp#L4) |
| `var cancelled: bool = false;` | Run terminated via VS Code cancellation token | [L5](../model/VsCodeVerify.dpp#L5) |
| `var timedOut: bool = false;` | Run terminated via timeout timer | [L6](../model/VsCodeVerify.dpp#L6) |
| `event SPAWN;` | Child CLI process spawned | [L8](../model/VsCodeVerify.dpp#L8) |
| `event CLOSE;` | Child CLI process closed normally | [L9](../model/VsCodeVerify.dpp#L9) |
| `event TIMEOUT;` | Execution timeout elapsed | [L10](../model/VsCodeVerify.dpp#L10) |
| `event CANCEL;` | VS Code cancellation token triggered | [L11](../model/VsCodeVerify.dpp#L11) |
| `event ERROR;` | Child process emitted spawn/runtime error | [L12](../model/VsCodeVerify.dpp#L12) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Completed` | `TIMEOUT` | EVENT_UNHANDLED | normal-complete-ignores-late-events |
| `TimedOut` | `CLOSE` | EVENT_UNHANDLED | timeout-prevents-late-close |
| `Cancelled` | `CLOSE` | EVENT_UNHANDLED | cancel-prevents-late-close |
| `Idle` | `CANCEL` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `CLOSE` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `ERROR` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `TIMEOUT` | EVENT_UNHANDLED | reject-idle |
| `Running` | `SPAWN` | EVENT_UNHANDLED | reject-running |
| `Completed` | `CANCEL` | EVENT_UNHANDLED | reject-completed |
| `Completed` | `CLOSE` | EVENT_UNHANDLED | reject-completed |
| `Completed` | `ERROR` | EVENT_UNHANDLED | reject-completed |
| `Completed` | `SPAWN` | EVENT_UNHANDLED | reject-completed |
| `Completed` | `TIMEOUT` | EVENT_UNHANDLED | reject-completed |
| `TimedOut` | `CANCEL` | EVENT_UNHANDLED | reject-timedout |
| `TimedOut` | `CLOSE` | EVENT_UNHANDLED | reject-timedout |
| `TimedOut` | `ERROR` | EVENT_UNHANDLED | reject-timedout |
| `TimedOut` | `SPAWN` | EVENT_UNHANDLED | reject-timedout |
| `TimedOut` | `TIMEOUT` | EVENT_UNHANDLED | reject-timedout |
| `Cancelled` | `CANCEL` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `CLOSE` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `ERROR` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `SPAWN` | EVENT_UNHANDLED | reject-cancelled |
| `Cancelled` | `TIMEOUT` | EVENT_UNHANDLED | reject-cancelled |
| `Errored` | `CANCEL` | EVENT_UNHANDLED | reject-errored |
| `Errored` | `CLOSE` | EVENT_UNHANDLED | reject-errored |
| `Errored` | `ERROR` | EVENT_UNHANDLED | reject-errored |
| `Errored` | `SPAWN` | EVENT_UNHANDLED | reject-errored |
| `Errored` | `TIMEOUT` | EVENT_UNHANDLED | reject-errored |

## 要求とテスト / Traceability

[Cases](../tests/VsCodeVerify.tests.json) · [Origins](../tests/VsCodeVerify.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Complete | normal-complete-ignores-late-events |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Timeout | timeout-prevents-late-close |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Cancel | cancel-prevents-late-close |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Fail | spawn-error-settles-errored |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | — | reject-idle |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn | reject-running |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Complete | reject-completed |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Timeout | reject-timedout |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Cancel | reject-cancelled |
| [VSCODE-VERIFY-1](../requirements/vscode.md#vscode-verify-1-single-settlement-guarantee) | Spawn → Fail | reject-errored |
