# VsCodePreview Requirements

Requirements for the VS Code live SVG diagram preview Webview lifecycle (`design/sml/model/VsCodePreview.dpp`), mapped to `editors/vscode-stateprove/vscode-preview.cjs` and `editors/vscode-stateprove/extension.js`.

## VSCODE-PREVIEW-1: Panel Lifecycle, Debounce, and Stale-Render Guard
- Starts in `Closed` with `panelOpen = false`.
- Opening the preview (`OPEN`) from `Closed` sets `panelOpen = true`, creates the Webview panel, and enters `Open.Rendering` (`Open`).
- Invoking `OPEN` while already `Open` reveals the existing panel and triggers a fresh render (`Reveal`).
- Editing a `.dpp` document (`EDIT`) while `Open` cancels any pending debounce timer and enters `Open.Debouncing` (`Edit`); when the 400ms debounce timer fires (`DEBOUNCE_FIRE`), it enters `Open.Rendering` (`DebounceFire`).
- Saving or switching to a `.dpp` editor (`REFRESH`) while `Open` cancels any pending debounce timer and immediately enters `Open.Rendering` (`Refresh`).
- When an asynchronous SVG render completes (`RENDER_DONE(isCurrent)`):
  - If `isCurrent == true` while `Open.Rendering`, posts the SVG or error message to the Webview and enters `Open.Idle` (`RenderCurrent`).
  - If `isCurrent == false` while `Open.Rendering`, drops the stale result without touching the Webview (`RenderStale`).
  - If `RENDER_DONE` arrives while `Open.Debouncing` or `Open.Idle`, it is ignored (stale result from an earlier render).
- Disposing the Webview panel (`DISPOSE`) from any `Open` substate clears timers, sets `panelOpen = false`, and returns to `Closed` (`Dispose`).
