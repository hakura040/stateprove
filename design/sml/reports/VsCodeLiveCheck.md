# VsCodeLiveCheck

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#vscodelivecheck) · [Adapter](../../../editors/vscode-stateprove/vscode-live-check.cjs) · [Generated](../../../editors/vscode-stateprove/vscode-live-check-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 12 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 5/5 | 6/6 | 4/4 | 100% | 100% |

## 実行例 / Sequence

[Test: check-now-drops-stale-and-applies-current](../tests/VsCodeLiveCheck.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as VsCodeLiveCheck
  A->>M: CHECK_NOW
  M-->>A: Active.Checking / OK
  A->>M: CHECK_DONE (isCurrent=false)
  M-->>A: Active.Checking / OK
  A->>M: CHECK_DONE (isCurrent=true)
  M-->>A: Active.Idle / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Active.Idle` | `NOT checking` | [L15](../model/VsCodeLiveCheck.dpp#L15) |
| `Active.Debouncing` | `NOT checking` | [L16](../model/VsCodeLiveCheck.dpp#L16) |
| `Active.Checking` | `checking` | [L17](../model/VsCodeLiveCheck.dpp#L17) |
| `Disposed` | `NOT checking` | [L19](../model/VsCodeLiveCheck.dpp#L19) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| CheckNow | `Active` | `CHECK_NOW` | — | `{ checking = true; }` | `Active.Checking` | [L21](../model/VsCodeLiveCheck.dpp#L21) |
| Edit | `Active` | `EDIT` | — | `{ checking = false; }` | `Active.Debouncing` | [L24](../model/VsCodeLiveCheck.dpp#L24) |
| DebounceFire | `Active.Debouncing` | `DEBOUNCE_FIRE` | — | `{ checking = true; }` | `Active.Checking` | [L27](../model/VsCodeLiveCheck.dpp#L27) |
| ApplyResult | `Active.Checking` | `CHECK_DONE` | `isCurrent` | `{ checking = false; }` | `Active.Idle` | [L30](../model/VsCodeLiveCheck.dpp#L30) |
| DropStale | `Active.Checking` | `CHECK_DONE` | `NOT isCurrent` | — | `internal` | [L34](../model/VsCodeLiveCheck.dpp#L34) |
| Dispose | `Active` | `DISPOSE` | — | `{ checking = false; }` | `Disposed` | [L37](../model/VsCodeLiveCheck.dpp#L37) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var checking: bool = false;` | True while a live check subprocess is in flight | [L4](../model/VsCodeLiveCheck.dpp#L4) |
| `event CHECK_NOW;` | Document opened or saved; check immediately | [L6](../model/VsCodeLiveCheck.dpp#L6) |
| `event EDIT;` | Document edited; debounce live check | [L7](../model/VsCodeLiveCheck.dpp#L7) |
| `event DEBOUNCE_FIRE;` | 400ms edit debounce timer elapsed | [L8](../model/VsCodeLiveCheck.dpp#L8) |
| `event CHECK_DONE(isCurrent: bool);` | Asynchronous stateprove check finished (isCurrent) | [L9](../model/VsCodeLiveCheck.dpp#L9) |
| `event DISPOSE;` | Extension deactivated and timers cleared | [L10](../model/VsCodeLiveCheck.dpp#L10) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Disposed` | `CHECK_NOW` | EVENT_UNHANDLED | edit-debounce-check-and-dispose |
| `Active.Idle` | `CHECK_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-active-idle |
| `Active.Idle` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-active-idle |
| `Active.Debouncing` | `CHECK_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-active-debouncing |
| `Active.Checking` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-active-checking |
| `Disposed` | `CHECK_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-disposed |
| `Disposed` | `CHECK_NOW` | EVENT_UNHANDLED | reject-disposed |
| `Disposed` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-disposed |
| `Disposed` | `DISPOSE` | EVENT_UNHANDLED | reject-disposed |
| `Disposed` | `EDIT` | EVENT_UNHANDLED | reject-disposed |

## 要求とテスト / Traceability

[Cases](../tests/VsCodeLiveCheck.tests.json) · [Origins](../tests/VsCodeLiveCheck.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | CheckNow → DropStale → ApplyResult | check-now-drops-stale-and-applies-current |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit → DebounceFire → Dispose | edit-debounce-check-and-dispose |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | — | reject-active-idle |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit | reject-active-debouncing |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | CheckNow | reject-active-checking |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit → DebounceFire → Dispose | reject-disposed |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | CheckNow → CheckNow | handle-active-checking-check_now |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | CheckNow → Edit | handle-active-checking-edit |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit → CheckNow | handle-active-debouncing-check_now |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit → Dispose | handle-active-debouncing-dispose |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Edit → Edit | handle-active-debouncing-edit |
| [VSCODE-LIVE-CHECK-1](../requirements/vscode-live-check.md#vscode-live-check-1-debounce-and-stale-diagnostic-guard) | Dispose | handle-active-idle-dispose |
