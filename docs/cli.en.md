# CLI reference

[日本語](cli.md) · [CI](ci.en.md) · [Inputs](compatibility.en.md)

Use npx stateprove after local installation. For verification, 0 means success in scope, 1 a violation and 2 an error or inconclusive result. Batch errors take precedence over violations. compare returns 2 for changes requiring review. check and fmt use their own diagnostic statuses.

Flags depend on the command. The ts and v6 commands accept the forms shown below.

~~~text
Usage: stateprove <file.dpp | file.json | file.cjs> [options]
       stateprove ci-diff <directory> [trusted-baseline.json]
       stateprove init [directory] [--typed]
       stateprove doctor [v5|v6] [--json]
       stateprove compare <baseline.json> <current.json>
       stateprove check <file.dpp> [--json]
       stateprove fix <file.dpp> [--all] [--write] [--json]
       stateprove fmt <file.dpp> [--write]
       stateprove ts <model.ts|model.ts.txt> [--json]                 (unbounded symbolic proof for TypeScript models)
       stateprove verify <file.ts|dir> [--strict-ci]          (finite typed exploration for XState TypeScript)
       stateprove inspect <directory>           (scan TypeScript without executing it)
       stateprove xstate <trusted.cjs> [--actor]                 (XState v5/v6 finite exploration)
       stateprove xstate <model.json> --prove                    (symbolic proof for supported v5 JSON)
       stateprove xstate <model.ts> --prove [--actor]             (symbolic proof for supported v6 TypeScript)
       stateprove v6 <trusted.cjs> [--actor] [--initial-only]              (explore XState v6 project config)
       stateprove infer-async <machine.cjs|ts>  (infer async invoke/timer exploration options)
       stateprove verify-trace <machine> <trace.json>

Options:
  Trust only reviewed projects for verify and v6. Both execute code. Use ts for static analysis.
  --lang <en|ja>       Display language (or STATEPROVE_LANG)
  --timeout <ms>       Verification timeout in milliseconds, or with a unit: 8s, 2min (default: 120000)
  --depth <n>          BMC / unroll depth (default: 30)
  --solver <own|z3>    SMT solver backend (default: own)
  --skip-overflow      Skip Phase 2 (53-bit safe integer overflow analysis)
  --property <expr>    Verify an invariant property expression
  --json               Output full result as JSON
  --json-trace         Output JSONL telemetry/trace record
  --sarif              Output SARIF 2.1.0 report for CI / GitHub Actions
  --junit              Output JUnit XML report for CI systems
  --emit-node-test     Generate a node:test regression from a DPP or XState v5 counterexample
  --emit-vitest        Generate Vitest/Jest regression test from counterexample
  --to-mermaid         Convert .dpp model to Mermaid stateDiagram-v2
  --to-xstate          Convert .dpp model to XState v5 JavaScript module
  --to-svg             Render .dpp model as standalone SVG statechart diagram
  --from-mermaid       Convert Mermaid stateDiagram-v2 (.mmd/.md) to .dpp 1.0
  --from-scxml         Convert W3C SCXML (.scxml/.xml) to .dpp 1.0
  --to-dpp             Convert XState v5 config (.json/.cjs) to .dpp 1.0
  --abstract           Report abstractResult only (overall UNKNOWN)
  --trace-bundle       Export a failing --explore trace with its options and SHA-256 checksums
  --trace-html         Print an interactive HTML timeline instead of exploration JSON
  --actor-system       Run trusted synchronous XState actors with --explore
  --explore FILE       Explore a .cjs or .ts XState machine using finite JSON event options (JSON output)
  --all                With "fix", also apply heuristic typo/guess repairs
  --write, -w          Write formatted or fixed .dpp output back in place
  --escalate-z3        Auto-escalate to external Z3 CLI only if pure-JS returns UNKNOWN
  --export-chc         Export model as Constrained Horn Clauses (SMT-LIB2)
  --export-smt2        Export bounded unrolling as SMT-LIB2
  --explain            Replay DPP failure and suggest where to inspect
  --strict-ci          Require proof and certificate for DPP, reject unchecked candidates for verify
  --verify-cert        Print independent certificate verification status
  --lean-gen           Generate Lean 4 V53 operational semantics model (.dpp only)
  --emit-lean          Emit full Lean 4 IC3 proof certificate (init_ok, inv_reach, no_error)
  --certify-lean       Generate and independently verify Lean 4 certificate using Lean 4 CLI
  --lean-out <path>    Write generated Lean 4 code/certificate to a file
  --lean-bin <path>    Path to Lean 4 executable (default: lean)
  --ablation <flags>   Comma-separated toggles: no-ice,no-widen,no-interp,no-accel
  --mcp                Start stdio MCP server for AI coding agents
  -v, --version        Show CLI version
  -h, --help           Show this help message
~~~

~~~text
stateprove ts <model.ts|model.ts.txt> [--json]
Static analysis of named machine and invariant exports.
~~~

~~~text
stateprove v6 <trusted.cjs> [--actor] [--json|--sarif|--junit] [--initial-only]
Run trusted configurations only. Use --initial-only for a zero-transition check.
~~~

~~~text
stateprove xstate <trusted.cjs> [--actor] [--json]
stateprove xstate <model.json> --prove [--json]
stateprove xstate <model.ts|model.ts.txt> --prove [--actor] [--json]
CJS executes project code. Use --actor only with trusted models.
~~~
