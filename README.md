# Stateprove

[Verify AI-generated XState code with MCP](https://hakura040.github.io/stateprove/mcp.html) · [Claude Code / Codex](docs/agents.en.md)

[![npm](https://img.shields.io/npm/v/%40stateprove%2Fcli.svg)](https://www.npmjs.com/package/@stateprove/cli)
[![CI](https://github.com/hakura040/stateprove/actions/workflows/ci.yml/badge.svg)](https://github.com/hakura040/stateprove/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue)](LICENSE-MIT) · [Apache 2.0](LICENSE-APACHE)

[日本語](README.ja.md) · **English**　｜　[Guides](docs/index.en.md) · [CLI](docs/cli.en.md) · [CI](docs/ci.en.md)

**[▶ Try the Playground — no install](https://hakura040.github.io/stateprove/playground/?lang=en#demo=stock)** · [Offline version](docs/index.en.md#browser) · [Model size and performance](https://hakura040.github.io/stateprove/capacity.html)

Stateprove checks state machines written in XState or DPP, a custom domain-specific language (DSL). It can find a sequence of events that breaks a rule. For supported models, it can also prove that the rule holds for any number of steps.

**If you have three items in stock, can a fourth order slip through?** In the example below, the machine accepts an order even when stock reaches zero.

```text
Stock 3 ── TAKE → 2 ── TAKE → 1 ── TAKE → 0 ── TAKE → −1  ✗
```

The demo runs automatically. The fourth order triggers `FAILS`. Change `guard stock >= 0;` to `guard stock > 0;` and select **Verify** to see `PROVED`.

[Install in your project](docs/install.en.md) · [Check XState support](docs/compatibility.en.md)

**Trust boundary**  Use `ts` for static TypeScript analysis. Only run `verify`, `v6` and actor replay on trusted projects. They execute project code with your permissions.

[XState v5](https://hakura040.github.io/stateprove/xstate-v5.html) · [XState v6 beta](https://hakura040.github.io/stateprove/xstate-v6.html) · [Examples](https://hakura040.github.io/stateprove/examples.html)

A 100-order test passes. Replay order 101 on an XState actor, then prove the corrected inventory model.

[![XState · TAKE × 101 · −1 → PROVED](site/demo.gif)](examples/compare/README.md)

[StackBlitz](https://stackblitz.com/github/hakura040/stateprove/tree/main/examples/compare?startScript=start) · [SML / DPP](design/sml/shared/README.md)

## Install from npm

~~~sh
npm install -D -E @stateprove/cli@0.3.0
npx stateprove init
npx stateprove ts stateprove/stock.ts.txt
~~~

Expect `PROVED`. See [XState](docs/compatibility.en.md) and [MCP](docs/mcp.en.md).

## Run from source

You need Node.js 22 and npm. [Already have the package archives?](packages/cli/README.md)

```sh
git clone https://github.com/hakura040/stateprove.git
cd stateprove
npm ci
```

## Find and fix a bug

Check the [buggy stock model](examples/ts/stock-bug.ts).

```sh
node packages/cli/bin/stateprove.cjs ts examples/ts/stock-bug.ts
```

Expect **FAILS** (exit 1). Look for four `TAKE` events in `replay`. The [fixed model](examples/ts/stock.ts) changes the guard from `units >= 0` to `units > 0`. Check it separately.

```sh
node packages/cli/bin/stateprove.cjs ts examples/ts/stock.ts
```

**PROVED** (exit 0) means stock cannot go negative in this model. **UNKNOWN** means the check is inconclusive. [Interpret results](docs/compatibility.en.md)

## Check your own model

| Goal | Next step |
|---|---|
| Verify an XState machine | [v5 actor replay](docs/xstate-v5.en.md) · [v6 beta exploration](docs/xstate-v6.en.md) · [Static TypeScript proofs](docs/typescript-v6.en.md) |
| Write a rule to prevent duplicate charges | [DPP tutorial](docs/first-proof.en.md) |
| Catch missing checks or changed assumptions | [CI and comparison](docs/ci.en.md) |

[All guides](docs/index.en.md) · [Developer resources](CONTRIBUTING.md) · [MIT](LICENSE-MIT) / [Apache-2.0](LICENSE-APACHE)
