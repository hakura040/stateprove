# Stateprove guides

[Verify AI-generated XState code with MCP](https://hakura040.github.io/stateprove/mcp.html) · [Claude Code / Codex](agents.en.md)

[Home](../README.md) · [日本語](index.md)

**[▶ Try the Playground — no install](https://hakura040.github.io/stateprove/playground/?lang=en#demo=stock)** · [Model size and performance](https://hakura040.github.io/stateprove/capacity.html)

## Get started

- [Reproduce a stock bug](../README.md#run-from-source) and find out why the fourth order succeeds.
- [Install in your project](install.en.md) to use the CLI from a local npm project.
- [Inputs and guarantees](compatibility.en.md) explains PROVED, EXHAUSTED and UNKNOWN.

## Browser

The demo runs automatically. The fourth order triggers `FAILS`. Change `guard stock >= 0;` to `guard stock > 0;` and select **Verify** to see `PROVED`.

The link above opens a fixed version on Raw.githack. For private models, download the HTML and use it offline.

Open the downloaded [Playground HTML](../packages/playground/index.html) in your browser. No server or npm install is required. Select English, choose **Samples → Pump control** and inspect the failing path under **Results**.

Saving is off by default. Open **History** to enable draft and snapshot storage or erase the editor, saved models and current URL fragment. Turning off saving leaves existing copies in place. A shared link, embed or PR report contains the full model. Open shared models for review, then choose Verify. Clearing the page cannot revoke links, clipboard copies or browser history.

## Write and check a specification

| Input | Guide |
|---|---|
| XState v5 | [Actor replay and timelines](xstate-v5.en.md) · [Promises and timers](xstate-async.en.md) |
| XState v6 beta | [Multi-actor exploration, time and fairness](xstate-v6.en.md) · [Static TypeScript proofs](typescript-v6.en.md) |
| DPP | [Fix a duplicate charge](first-proof.en.md) · [Syntax and types](dpp-language.en.md) |
| AI coding agent | [MCP setup](mcp.en.md) · [Agent skill](../skills/stateprove-dpp/SKILL.md) |

## Investigate and maintain

- [Replay a counterexample](first-proof.en.md) · [Save and replay a trace](traces.en.md)
- [CI and upgrades](ci.en.md) · [Commands and exit codes](cli.en.md)
- [Installation and troubleshooting](../packages/cli/README.md) · [Language settings](localization.md)
- [Developer and research resources](../CONTRIBUTING.md)

- [Research API and Lean proofs](research.en.md)
