# CliBatchRun Requirements

Requirements for multi-file CLI result and exit-code aggregation (`design/sml/model/CliBatchRun.dpp`), mapped to `packages/cli/src/cli-batch-machine.cjs` and `packages/cli/src/cli-batch.cjs` (called from `packages/cli/src/cli.cjs`).

## CLI-BATCH-1: Exit-Code Precedence
- A batch run starts in `Idle`, enters `Collecting` on `START`, records zero or more file verdicts, and transitions to `Done` on `FINISH`.
- Verdicts update three flags:
  - `RECORD_PASS` leaves all failure flags unchanged.
  - `RECORD_FAIL` sets `hasFail = true`.
  - `RECORD_INCOMPLETE(strictCi: true)` sets `hasIncomplete = true`; when `strictCi == false`, `hasIncomplete` is unchanged.
  - `RECORD_ERROR` sets `hasError = true`.
- Exit code precedence in `Done`: `hasError` -> `2`, else `hasFail || hasIncomplete` -> `1`, else `0`.
- FINISH selects FinishError, FinishFail, FinishIncomplete or FinishPass in the model. The adapter reads exitCode only in Done. Mixed violations and input errors must return 2 in either file order.
- Calls before START and after FINISH are rejected. Late records cannot change a completed batch. A child status of 2 (including UNKNOWN) is an error even without strict mode.
