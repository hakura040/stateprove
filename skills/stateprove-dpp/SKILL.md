---
name: stateprove-dpp
description: Write and formally verify .dpp 1.0 state machine specifications using Stateprove CLI or MCP before implementing production code.
---

# Stateprove `.dpp` Specification & Formal Verification Skill

Use this skill when designing stateful protocols, approval workflows, retry logic, device controllers, or embedded state machines. Write the specification in `.dpp 1.0` first, formally prove safety with Stateprove (`PROVED`), eliminate any counterexamples (`FAILS`), and then implement production code.

[日本語](SKILL.ja.md) · [MCP setup and tool reference](../../docs/mcp.en.md)

## Core `.dpp 1.0` Rules

1. Always start with `language dpp 1.0;` and a single `model <Name> { ... }`.
2. Logical operators MUST be uppercase words: `AND`, `OR`, `XOR`, `NOT` (never `&&`, `||`, `!`).
3. Do not chain comparisons: write `x >= 0 AND x <= 10`, not `0 <= x <= 10`.
4. `enum` members end with semicolons `;`, not commas: `enum Mode { Idle; Run; }`.
5. `real` literals require a decimal point (`0.0`, not `0`). No implicit `int`/`real` mixing; use `to_real(x)`.
6. Composite states MUST declare `initial <DirectChild>;`. State paths are fully qualified from the top-level state (never include the model name).
7. Transition syntax:
   - `transition Id from Source on Trigger external to TargetPath priority Prio { guard ...; action { ... } }`
   - `transition Id from Source on Trigger internal priority Prio { guard ...; action { ... } }`
   - Body `{}` is required even when empty; `guard` must precede `action`.
   - `Prio` is one of `interrupt`, `high`, `normal`, `low`.

## Verification Workflow

### Via CLI
From a checkout after npm ci, use a trusted local CLI. Replace model.dpp with your own file. Review proposed edits before applying them.
```bash
# Check syntax & get didYouMean / fix hints
node packages/cli/bin/stateprove.cjs --lang en check model.dpp

# Auto-fix common writing mistakes & typos
node packages/cli/bin/stateprove.cjs --lang en fix model.dpp --json
node packages/cli/bin/stateprove.cjs --lang en fix model.dpp --all --json

# Formal safety + 53-bit overflow verification
node packages/cli/bin/stateprove.cjs --lang en model.dpp

# JSON output for automated inspection
node packages/cli/bin/stateprove.cjs --lang en model.dpp --json

# Check an additional invariant property
node packages/cli/bin/stateprove.cjs --lang en model.dpp --property "count <= 10"

# Convert between .dpp, Mermaid, XState v5, and SVG
node packages/cli/bin/stateprove.cjs --lang en model.dpp --to-mermaid
node packages/cli/bin/stateprove.cjs --lang en model.dpp --to-xstate
node packages/cli/bin/stateprove.cjs --lang en model.dpp --to-svg > diagram.svg
node packages/cli/bin/stateprove.cjs --lang en machine.json --abstract --to-dpp

# Emit full Lean 4 proof certificate
node packages/cli/bin/stateprove.cjs --lang en model.dpp --emit-lean --lean-out Cert.lean
```

### Via MCP Server (`node packages/cli/bin/stateprove.cjs --lang en --mcp`)
- Start with `review_dpp` and empty arguments for a draft. Replace sample assumptions. Pass source text to review the revised model. Check isError before parsing content[0].text as JSON. When present, content[1].text contains human guidance.
- Call `check_dpp` with `{ "source": "<.dpp text>" }` to get line/column diagnostics, `didYouMean` suggestions, hints, and patches.
- Call `fix_dpp` with `{ "source": "<.dpp text>", "all": false }` (or `"all": true` for typo guesses) to auto-repair `.dpp` syntax mistakes.
- Call `prove_dpp` with `{ "source": "<.dpp text>" }` (if the source has compile errors, it returns structured `COMPILE_ERROR` diagnostics with hints and `autoFix` status).
- If `result === "FAILS"`, inspect `code`, `message`, and `replay` steps, save a regression, fix the behavior and re-run. Do not weaken the invariant to force a pass. Report UNKNOWN and NOT_EXCLUDED as unresolved. Check the certificate and numeric scope before claiming safety.
- Optionally call `certify_lean` to issue a standalone Lean 4 proof certificate (`init_ok`, `inv_reach`, `no_error`).

[DPP 1.0 reference](../../docs/dpp-language.en.md) · [First proof](../../docs/first-proof.en.md)
