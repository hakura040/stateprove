# CliBatchRun

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#clibatchrun) · [Adapter](../../../packages/cli/src/cli-batch.cjs) · [Generated](../../../packages/cli/src/cli-batch-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 10 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 3/3 | 10/10 | 12/12 | 100% | 100% |

## 実行例 / Sequence

[Test: pass-and-relaxed-incomplete-stays-clean](../tests/CliBatchRun.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as CliBatchRun
  A->>M: START
  M-->>A: Collecting / OK
  A->>M: RECORD_PASS
  M-->>A: Collecting / OK
  A->>M: RECORD_INCOMPLETE (strictCi=false)
  M-->>A: Collecting / OK
  A->>M: FINISH
  M-->>A: Done / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Idle` | `NOT hasError AND NOT hasFail AND NOT hasIncomplete` | [L17](../model/CliBatchRun.dpp#L17) |
| `Done` | `(hasError AND exitCode == 2) OR (NOT hasError AND (hasFail OR hasIncomplete) AND exitCode == 1) OR (NOT hasError AND NOT hasFail AND NOT hasIncomplete AND exitCode == 0)` | [L20](../model/CliBatchRun.dpp#L20) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Start | `Idle` | `START` | — | — | `Collecting` | [L25](../model/CliBatchRun.dpp#L25) |
| RecordPass | `Collecting` | `RECORD_PASS` | — | — | `internal` | [L26](../model/CliBatchRun.dpp#L26) |
| RecordFail | `Collecting` | `RECORD_FAIL` | — | `{ hasFail = true; }` | `internal` | [L27](../model/CliBatchRun.dpp#L27) |
| RecordIncompleteStrict | `Collecting` | `RECORD_INCOMPLETE` | `strictCi` | `{ hasIncomplete = true; }` | `internal` | [L30](../model/CliBatchRun.dpp#L30) |
| RecordIncompleteRelaxed | `Collecting` | `RECORD_INCOMPLETE` | `NOT strictCi` | — | `internal` | [L34](../model/CliBatchRun.dpp#L34) |
| RecordError | `Collecting` | `RECORD_ERROR` | — | `{ hasError = true; }` | `internal` | [L37](../model/CliBatchRun.dpp#L37) |
| FinishError | `Collecting` | `FINISH` | `hasError` | `{ exitCode = 2; }` | `Done` | [L40](../model/CliBatchRun.dpp#L40) |
| FinishFail | `Collecting` | `FINISH` | `NOT hasError AND hasFail` | `{ exitCode = 1; }` | `Done` | [L44](../model/CliBatchRun.dpp#L44) |
| FinishIncomplete | `Collecting` | `FINISH` | `NOT hasError AND NOT hasFail AND hasIncomplete` | `{ exitCode = 1; }` | `Done` | [L48](../model/CliBatchRun.dpp#L48) |
| FinishPass | `Collecting` | `FINISH` | `NOT hasError AND NOT hasFail AND NOT hasIncomplete` | `{ exitCode = 0; }` | `Done` | [L52](../model/CliBatchRun.dpp#L52) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var exitCode: int = 0;` | Final batch status, meaningful only in Done | [L4](../model/CliBatchRun.dpp#L4) |
| `var hasError: bool = false;` | At least one file exited with error (code 2) | [L5](../model/CliBatchRun.dpp#L5) |
| `var hasFail: bool = false;` | At least one file failed verification (code 1) | [L6](../model/CliBatchRun.dpp#L6) |
| `var hasIncomplete: bool = false;` | At least one incomplete proof under --strict-ci | [L7](../model/CliBatchRun.dpp#L7) |
| `event START;` | Begin multi-file batch verification run | [L9](../model/CliBatchRun.dpp#L9) |
| `event RECORD_PASS;` | Record a file with exit code 0 | [L10](../model/CliBatchRun.dpp#L10) |
| `event RECORD_FAIL;` | Record a file with exit code 1 (FAILS) | [L11](../model/CliBatchRun.dpp#L11) |
| `event RECORD_INCOMPLETE(strictCi: bool);` | Record an incomplete proof (strictCi flag) | [L12](../model/CliBatchRun.dpp#L12) |
| `event RECORD_ERROR;` | Record a file with exit code 2 (error) | [L13](../model/CliBatchRun.dpp#L13) |
| `event FINISH;` | Finalize batch and compute exit code | [L14](../model/CliBatchRun.dpp#L14) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Done` | `RECORD_PASS` | EVENT_UNHANDLED | strict-incomplete-fail-and-error |
| `Idle` | `FINISH` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `RECORD_ERROR` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `RECORD_FAIL` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `RECORD_INCOMPLETE (strictCi=true)` | EVENT_UNHANDLED | reject-idle |
| `Idle` | `RECORD_PASS` | EVENT_UNHANDLED | reject-idle |
| `Collecting` | `START` | EVENT_UNHANDLED | reject-collecting |
| `Done` | `FINISH` | EVENT_UNHANDLED | reject-done |
| `Done` | `RECORD_ERROR` | EVENT_UNHANDLED | reject-done |
| `Done` | `RECORD_FAIL` | EVENT_UNHANDLED | reject-done |
| `Done` | `RECORD_INCOMPLETE (strictCi=true)` | EVENT_UNHANDLED | reject-done |
| `Done` | `RECORD_PASS` | EVENT_UNHANDLED | reject-done |
| `Done` | `START` | EVENT_UNHANDLED | reject-done |

## 要求とテスト / Traceability

[Cases](../tests/CliBatchRun.tests.json) · [Origins](../tests/CliBatchRun.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordPass → RecordIncompleteRelaxed → FinishPass | pass-and-relaxed-incomplete-stays-clean |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordIncompleteStrict → RecordFail → RecordError → FinishError | strict-incomplete-fail-and-error |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordFail → FinishFail | batch-fail |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordError → FinishError | batch-error |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordError → RecordFail → FinishError | batch-error-fail |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordFail → RecordError → FinishError | batch-fail-error |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordIncompleteStrict → FinishIncomplete | batch-incomplete |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | — | reject-idle |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start | reject-collecting |
| [CLI-BATCH-1](../requirements/cli-batch.md#cli-batch-1-exit-code-precedence) | Start → RecordFail → FinishFail | reject-done |
