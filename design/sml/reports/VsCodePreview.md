# VsCodePreview

[一覧 / Overview](README.md) · [Diagram](../DIAGRAMS.md#vscodepreview) · [Adapter](../../../editors/vscode-stateprove/vscode-preview.cjs) · [Generated](../../../editors/vscode-stateprove/vscode-preview-machine.cjs)

## 検証結果 / Verification

Stateprove PROVED · overflow NONE · 14 replay cases passed. SML coverage (covered / total):

| 状態 / States | 遷移 / Transitions | ガード分岐 / Branches | Handled cells | Unhandled cells |
| --- | --- | --- | --- | --- |
| 5/5 | 8/8 | 4/4 | 100% | 100% |

## 実行例 / Sequence

[Test: edit-debounce-and-refresh](../tests/VsCodePreview.tests.json)

```mermaid
sequenceDiagram
  participant A as Test driver
  participant M as VsCodePreview
  A->>M: OPEN
  M-->>A: Open.Rendering / OK
  A->>M: EDIT
  M-->>A: Open.Debouncing / OK
  A->>M: DEBOUNCE_FIRE
  M-->>A: Open.Rendering / OK
  A->>M: RENDER_DONE (isCurrent=true)
  M-->>A: Open.Idle / OK
  A->>M: REFRESH
  M-->>A: Open.Rendering / OK
  A->>M: DISPOSE
  M-->>A: Closed / OK
```

## 不変条件 / Invariants

| State | Invariant | DPP |
| --- | --- | --- |
| `Closed` | `NOT panelOpen` | [L14](../model/VsCodePreview.dpp#L14) |
| `Open` | `panelOpen` | [L18](../model/VsCodePreview.dpp#L18) |

## 状態遷移表 / Transitions

| Transition | From | Event | Guard | Action | To / Kind | DPP |
| --- | --- | --- | --- | --- | --- | --- |
| Open | `Closed` | `OPEN` | — | — | `Open.Rendering` | [L24](../model/VsCodePreview.dpp#L24) |
| Reveal | `Open` | `OPEN` | — | — | `Open.Rendering` | [L25](../model/VsCodePreview.dpp#L25) |
| Edit | `Open` | `EDIT` | — | — | `Open.Debouncing` | [L26](../model/VsCodePreview.dpp#L26) |
| Refresh | `Open` | `REFRESH` | — | — | `Open.Rendering` | [L27](../model/VsCodePreview.dpp#L27) |
| DebounceFire | `Open.Debouncing` | `DEBOUNCE_FIRE` | — | — | `Open.Rendering` | [L28](../model/VsCodePreview.dpp#L28) |
| RenderCurrent | `Open.Rendering` | `RENDER_DONE` | `isCurrent` | — | `Open.Idle` | [L29](../model/VsCodePreview.dpp#L29) |
| RenderStale | `Open.Rendering` | `RENDER_DONE` | `NOT isCurrent` | — | `internal` | [L32](../model/VsCodePreview.dpp#L32) |
| Dispose | `Open` | `DISPOSE` | — | `{ panelOpen = false; }` | `Closed` | [L35](../model/VsCodePreview.dpp#L35) |

## 用語 / Dictionary

| Declaration | Meaning | DPP |
| --- | --- | --- |
| `var panelOpen: bool = false;` | True while Webview panel is open | [L4](../model/VsCodePreview.dpp#L4) |
| `event OPEN;` | User invoked diagram preview command | [L6](../model/VsCodePreview.dpp#L6) |
| `event EDIT;` | Active .dpp document edited while preview is open | [L7](../model/VsCodePreview.dpp#L7) |
| `event REFRESH;` | Active .dpp document saved or editor switched | [L8](../model/VsCodePreview.dpp#L8) |
| `event DEBOUNCE_FIRE;` | 400ms edit debounce timer elapsed | [L9](../model/VsCodePreview.dpp#L9) |
| `event RENDER_DONE(isCurrent: bool);` | Asynchronous SVG render completed (isCurrent) | [L10](../model/VsCodePreview.dpp#L10) |
| `event DISPOSE;` | Preview Webview panel or extension disposed | [L11](../model/VsCodePreview.dpp#L11) |

## 拒否された操作 / Rejected operations

| State | Event | Result | Test |
| --- | --- | --- | --- |
| `Closed` | `RENDER_DONE (isCurrent=true)` | EVENT_UNHANDLED | open-stale-and-current-render-then-dispose |
| `Closed` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-closed |
| `Closed` | `DISPOSE` | EVENT_UNHANDLED | reject-closed |
| `Closed` | `EDIT` | EVENT_UNHANDLED | reject-closed |
| `Closed` | `REFRESH` | EVENT_UNHANDLED | reject-closed |
| `Closed` | `RENDER_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-closed |
| `Open.Idle` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-open-idle |
| `Open.Idle` | `RENDER_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-open-idle |
| `Open.Debouncing` | `RENDER_DONE (isCurrent=true)` | EVENT_UNHANDLED | reject-open-debouncing |
| `Open.Rendering` | `DEBOUNCE_FIRE` | EVENT_UNHANDLED | reject-open-rendering |

## 要求とテスト / Traceability

[Cases](../tests/VsCodePreview.tests.json) · [Origins](../tests/VsCodePreview.origin-declarations.json)

| Requirement | Fired transitions | Test ID |
| --- | --- | --- |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → RenderStale → RenderCurrent → Reveal → Dispose | open-stale-and-current-render-then-dispose |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit → DebounceFire → RenderCurrent → Refresh → Dispose | edit-debounce-and-refresh |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | — | reject-closed |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → RenderStale → RenderCurrent | reject-open-idle |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit | reject-open-debouncing |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open | reject-open-rendering |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit → Dispose | handle-open-debouncing-dispose |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit → Edit | handle-open-debouncing-edit |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit → Reveal | handle-open-debouncing-open |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Edit → Refresh | handle-open-debouncing-refresh |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → RenderStale → RenderCurrent → Dispose | handle-open-idle-dispose |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → RenderStale → RenderCurrent → Edit | handle-open-idle-edit |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Reveal | handle-open-rendering-open |
| [VSCODE-PREVIEW-1](../requirements/vscode-preview.md#vscode-preview-1-panel-lifecycle-debounce-and-stale-render-guard) | Open → Refresh | handle-open-rendering-refresh |
