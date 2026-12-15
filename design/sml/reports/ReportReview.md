# ReportReview

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#reportreview) · [Adapter](../../../packages/cli/src/project.cjs) · [Generated](../../../packages/cli/src/report-review-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 12 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 6/6 | 7/7 | 14/14 | 100% | 100% |

## 実行例 / Sequence

[Test: unchanged](../tests/ReportReview.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as ReportReview
  A->>M: BASELINE (complete=true)
  M-->>A: Ready / OK
  A->>M: CURRENT (violation=false, complete=true, changed=false)
  M-->>A: Passed / OK
  A->>M: CURRENT (violation=false, complete=true, changed=false)
  M-->>A: Passed / EVENT_UNHANDLED
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Waiting` | `exitCode == 2` | [L8](../model/ReportReview.dpp#L8) |
| `Ready` | `exitCode == 2` | [L9](../model/ReportReview.dpp#L9) |
| `Invalid` | `exitCode == 2` | [L10](../model/ReportReview.dpp#L10) |
| `Passed` | `exitCode == 0` | [L11](../model/ReportReview.dpp#L11) |
| `Failed` | `exitCode == 1` | [L12](../model/ReportReview.dpp#L12) |
| `Blocked` | `exitCode == 2` | [L13](../model/ReportReview.dpp#L13) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Accept | `Waiting` | `BASELINE` | `complete` | — | `Ready` | [L15](../model/ReportReview.dpp#L15) |
| Reject | `Waiting` | `BASELINE` | `NOT complete` | — | `Invalid` | [L18](../model/ReportReview.dpp#L18) |
| Violation | `Ready` | `CURRENT` | `violation` | `{ exitCode = 1; }` | `Failed` | [L21](../model/ReportReview.dpp#L21) |
| Match | `Ready` | `CURRENT` | `NOT violation AND complete AND NOT changed` | `{ exitCode = 0; }` | `Passed` | [L25](../model/ReportReview.dpp#L25) |
| Review | `Ready` | `CURRENT` | `NOT violation AND (NOT complete OR changed)` | — | `Blocked` | [L29](../model/ReportReview.dpp#L29) |
| NewViolation | `Invalid` | `CURRENT` | `violation` | `{ exitCode = 1; }` | `Failed` | [L32](../model/ReportReview.dpp#L32) |
| NoBaseline | `Invalid` | `CURRENT` | `NOT violation` | — | `Blocked` | [L36](../model/ReportReview.dpp#L36) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var exitCode: int = 2;` | CLI process status | [L4](../model/ReportReview.dpp#L4) |
| `event BASELINE(complete: bool);` | Load reference verdict | [L5](../model/ReportReview.dpp#L5) |
| `event CURRENT(violation: bool, complete: bool, changed: bool);` | Compare current verdict | [L6](../model/ReportReview.dpp#L6) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Passed` | `CURRENT (violation=false, complete=true, changed=false)` | EVENT_UNHANDLED | unchanged |
| `Blocked` | `CURRENT (violation=false, complete=true, changed=true)` | EVENT_UNHANDLED | changed |
| `Blocked` | `CURRENT (violation=false, complete=false, changed=false)` | EVENT_UNHANDLED | unknown |
| `Failed` | `CURRENT (violation=true, complete=false, changed=true)` | EVENT_UNHANDLED | violation |
| `Blocked` | `CURRENT (violation=false, complete=true, changed=false)` | EVENT_UNHANDLED | invalid |
| `Failed` | `CURRENT (violation=true, complete=false, changed=true)` | EVENT_UNHANDLED | invalid-violation |
| `Waiting` | `CURRENT (violation=true, complete=true, changed=true)` | EVENT_UNHANDLED | reject-waiting |
| `Ready` | `BASELINE (complete=true)` | EVENT_UNHANDLED | reject-ready |
| `Invalid` | `BASELINE (complete=true)` | EVENT_UNHANDLED | reject-invalid |
| `Passed` | `BASELINE (complete=true)` | EVENT_UNHANDLED | reject-passed |
| `Passed` | `CURRENT (violation=true, complete=true, changed=true)` | EVENT_UNHANDLED | reject-passed |
| `Failed` | `BASELINE (complete=true)` | EVENT_UNHANDLED | reject-failed |
| `Failed` | `CURRENT (violation=true, complete=true, changed=true)` | EVENT_UNHANDLED | reject-failed |
| `Blocked` | `BASELINE (complete=true)` | EVENT_UNHANDLED | reject-blocked |
| `Blocked` | `CURRENT (violation=true, complete=true, changed=true)` | EVENT_UNHANDLED | reject-blocked |

## 要求とテスト / Traceability

[Cases](../tests/ReportReview.tests.json) · [Origins](../tests/ReportReview.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Match | unchanged |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Review | changed |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Review | unknown |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Violation | violation |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Reject → NoBaseline | invalid |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Reject → NewViolation | invalid-violation |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | — | reject-waiting |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept | reject-ready |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Reject | reject-invalid |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Match | reject-passed |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Violation | reject-failed |
| [REVIEW-1](../requirements/report-review.md#review-1-input-contract) | Accept → Review | reject-blocked |
