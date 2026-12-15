# Stateprove VS Code Extension

Official VS Code extension for `.dpp 1.0` state machines and pure-JS formal verification with [Stateprove](https://github.com/hakura040/stateprove).

## Features

- **Syntax highlighting & snippets** for `.dpp 1.0` (`state`, `transition`, `invariant`, `timer`, `enum`, etc.)
- **Live diagnostics & Quick Fix**: real-time syntax/type checking on edit with `didYouMean` suggestions and one-click safe / heuristic auto-repair (`stateprove fix`)
- **One-click formal verification** (`Ctrl+Alt+V` / `Cmd+Alt+V`): async, cancellable verification with exact `FAILS` line diagnostics and root-cause fix guidance in the Problems panel & Output channel
- **Live click-to-jump SVG Statechart Preview** (`Ctrl+Alt+P` / `Cmd+Alt+P`): interactive pan/zoom diagram that updates live and jumps to the corresponding `state` or `transition` line on click
- **Canonical formatting** (`stateprove fmt`)

## Workspace trust / ワークスペースの信頼

Restricted Mode disables this extension. Check the project and its local CLI before granting trust. The extension runs the local CLI directly and does not fetch missing packages.
制限モードでは拡張を無効にします。信頼を許可する前にプロジェクトとローカルCLIを確認してください。

## Prerequisites

- Node.js `>= 20`
- Inside the Stateprove monorepo, the extension automatically detects `packages/cli/bin/stateprove.cjs`.
- For a separate workspace, [pack all five packages](../../docs/install.en.md) from a checkout or ZIP. Copy the five matching archives into the workspace's `vendor/` directory. Run `npm install -D -E ./vendor/*.tgz xstate@5.33.5` in Bash, then `npx stateprove doctor` from that workspace.
- Registry installation with `npm i -D @stateprove/cli` requires a published version. If the registry returns E404, use the archives above.

別のワークスペースでは[導入手順](../../docs/install.md)に沿って同じ版の5つの配布物を用意し、対象プロジェクトで `npx stateprove doctor --lang ja` を実行してください。

## Commands & Shortcuts

| Command | Shortcut | Toolbar |
| --- | --- | :---: |
| `Stateprove: Verify Current .dpp File` | `Ctrl+Alt+V` / `Cmd+Alt+V` | Shield icon |
| `Stateprove: Verify XState Machine` | — | — |
| `Stateprove: Preview SVG Statechart Diagram` | `Ctrl+Alt+P` / `Cmd+Alt+P` | Preview icon |
| `Stateprove: Fix .dpp Syntax & Typos (Safe)` | — | Wrench icon |
| `Stateprove: Fix .dpp Syntax & Typos (Include Guesses)` | — | — |
| `Stateprove: Format .dpp File` | — | — |

## Development / Packaging

Open `editors/vscode-stateprove` in VS Code and press `F5` to launch an Extension Development Host, or package with `vsce package`.
