# VsCodeLiveCheck Requirements

Requirements for the VS Code live `.dpp` diagnostics debounce and stale-result guard (`design/sml/model/VsCodeLiveCheck.dpp`), mapped to `editors/vscode-stateprove/vscode-live-check.cjs` and `editors/vscode-stateprove/extension.js`.

## VSCODE-LIVE-CHECK-1: Debounce and Stale-Diagnostic Guard
- Starts in `Idle` with `checking = false`.
- Opening or saving a `.dpp` document (`CHECK_NOW`) cancels any pending debounce timer and starts an immediate check (`CheckNow`), entering `Checking` with `checking = true`.
- Editing a `.dpp` document (`EDIT`) cancels any pending debounce timer and enters `Debouncing` with `checking = false` (`Edit`).
- When the 400ms edit debounce timer fires (`DEBOUNCE_FIRE`) in `Debouncing`, starts the check and enters `Checking` (`DebounceFire`).
- When the asynchronous `stateprove check` finishes (`CHECK_DONE(isCurrent)`) in `Checking`:
  - If `isCurrent == true`, applies diagnostics/status bar updates and returns to `Idle` (`ApplyResult`).
  - If `isCurrent == false`, discards the stale response and stays in `Checking` (`DropStale`).
- Disposing the extension (`DISPOSE`) from any state clears pending timers and enters `Disposed` (`Dispose`).
