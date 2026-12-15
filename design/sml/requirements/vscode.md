# VsCodeVerify Requirements

Requirements for the cancellable asynchronous CLI subprocess lifecycle (`design/sml/model/VsCodeVerify.dpp`), mapped to `editors/vscode-stateprove/extension.js` (`runStateproveAsync`) and `editors/vscode-stateprove/vscode-verify-machine.cjs`.

## VSCODE-VERIFY-1: Single-Settlement Guarantee
- Every `runStateproveAsync` invocation starts in `Idle`, transitions to `Running` on `SPAWN`, and settles at most once into one of four mutually exclusive terminal states:
  - `Completed` (child process closed normally: `settled && !cancelled && !timedOut`)
  - `TimedOut` (timeout fired before close: `settled && timedOut && !cancelled`)
  - `Cancelled` (VS Code cancellation token fired: `settled && cancelled && !timedOut`)
  - `Errored` (child spawn/runtime error: `settled && !cancelled && !timedOut`)
- On `TIMEOUT` or `CANCEL` in `Running`, the child process is killed and timers/subscriptions are disposed.
- Once in a terminal state, late `CLOSE`, `TIMEOUT`, `CANCEL`, or `ERROR` callbacks are ignored by the machine (`EVENT_UNHANDLED` or no-op), preventing double resolution.
