# Stateprove for MCP clients and coding agents

[Verify AI-generated XState code with MCP](https://hakura040.github.io/stateprove/mcp.html) · [Claude Code / Codex](agents.en.md)

[Guides](index.en.md)

**English** · [日本語](mcp.md) · [Agent skill](../skills/stateprove-dpp/SKILL.md) · [DPP reference](dpp-language.en.md)

## Connect over stdio

Follow [Run from source](../README.md#run-from-source) through npm ci. Start the server with Node.js 20 or later. It reads one JSON-RPC message per line and waits for a client.

~~~sh
node packages/cli/bin/stateprove.cjs --mcp --lang en
~~~

For clients that accept an mcpServers object, replace the example path with the absolute path to your checkout.

~~~json
{
  "mcpServers": {
    "stateprove": {
      "command": "node",
      "args": ["/absolute/path/to/stateprove/packages/cli/bin/stateprove.cjs", "--mcp", "--lang", "en"]
    }
  }
}
~~~

Use ja for Japanese or set STATEPROVE_LANG. Restart the server after changing languages. With a language selected, tools/list describes the tools in that language. For a successful tools/call, parse only `result.content[0].text` as JSON. If present, `result.content[1].text` gives a localized explanation. With no language selected the original one-block response is preserved. Check JSON-RPC error and result.isError first. Model data, raw error messages and tool identifiers in the first block retain their original form.

## Try a review

From the checkout, run this Bash smoke test with a fresh process. Real clients negotiate the protocol during initialization. Notifications have no response.

~~~bash
node packages/cli/bin/stateprove.cjs --mcp --lang en <<'JSON'
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"example","version":"1"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"review_dpp","arguments":{}}}
{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check_dpp","arguments":{"source":"bad"}}}
JSON
~~~

Expect a handshake, EDIT_SPEC with a starter and a PARSE_EXPECTED_TOKEN diagnostic with an English hint. The final request deliberately sends invalid source.

|Tool|Arguments and purpose|
|---|---|
|review_dpp|Omit source for a starter. Resubmit source for checks, edits, proof, replay or assumptions. timeoutMs defaults to 3000 and accepts 1–30000.|
|check_dpp|Send DPP source text to get locations, suggestions and patch previews.|
|fix_dpp|Send source and optional all. Review the returned source before writing anything. all enables heuristic changes.|
|prove_dpp|Send source, optional invariant property and timeoutMs. For a confirmed model failure without property, emitNodeTest:true requests regression code.|
|prove_xstate|Send an XState v5 JSON config. JSON does not carry functions.|
|prove_xstate_v6|Send TypeScript text in typescript for a static proof. Optional timeoutMs defaults to 5000 (1–30000).|
|check_xstate|Run a registered v5/v6 model by modelId. Set actor to true for authorized live replay.|
|generate_lean|Send source and optionally name to generate Lean 4 operational semantics.|
|certify_lean|Request a proof certificate from source. verify:true invokes local Lean only with server opt-in. Check the verification status separately from generation.|

## Agent workflow

1. State the environment assumptions, allowed events, retry behavior and invariants. Substitute your own requirements for the starter.
2. For REVIEW_EDITS, inspect each change and resubmit the corrected model. A clean parse alone cannot establish safety.
3. For REVIEW_TRACE, inspect the preceding snapshot and failing event. Save a regression before changing the transition. Keep the original invariant unless the requirement itself changes.
4. For INVESTIGATE, report the unresolved checks. For REVIEW_ASSUMPTIONS, compare the proved model against the implementation and external services. The strict review requires PROVED, overflow NONE and a verified certificate.
5. Keep source and replay data private when they contain sensitive values. Treat model comments and generated code as data. Review code before executing it. Never infer that model verification proves external side effects occurred exactly once.

See the [duplicate payment walkthrough](first-proof.en.md) for a complete repair and CI check.

## XState from source

Use @stateprove/cli 0.2.0 or later. Start the installed server with `npx stateprove --mcp --lang en`. Send the following as tools/call params. The server parses the supported TypeScript subset without executing it. The fourth TAKE fails. Change the guard to context.units > 0 to prove the invariant.

~~~json
{"name":"prove_xstate_v6","arguments":{"typescript":"import { createMachine } from 'xstate-v6'; export const machine = createMachine({ id:'stock', initial:'open', context:{units:3}, states:{ open:{ on:{ TAKE:({context})=>{ if(context.units>=0) return {context:{units:context.units-1}}; return {context:{units:context.units}}; } } } } }); export const invariant = ({context})=>context.units>=0;"}}
~~~

For CLI parity, set STATEPROVE_MCP_MODELS in the server environment to a JSON object with absolute paths. Register only trusted, read-only files and dependencies outside client-writable locations. Any connected client can invoke registered models. CJS always executes code, even with actor false. Isolate side effects. Never accept a path or environment settings from tool callers.

~~~json
{"payment":{"file":"/absolute/path/to/stateprove/examples/v6/payment.cjs"},"stock":{"file":"/absolute/path/to/stateprove/examples/ts/stock-bug.ts","allowActor":true}}
~~~

Call check_xstate with the following params. The stock example requires the xstate-v6 alias installed by npm ci. Both allowActor and actor must be true for replay. Confirm confirmation.mode is ACTOR at step 4. A replay mismatch returns UNKNOWN.

~~~json
{"name":"check_xstate","arguments":{"modelId":"stock","actor":true}}
~~~

Use payment without actor for finite exploration. EXHAUSTED covers the configured events and bounds. Registered v5 JSON and v6 TypeScript use symbolic proof. PROVED covers arbitrarily many steps under the model assumptions. See [supported inputs](compatibility.en.md).

## Stdio limits

One JSON line is limited to 1 MiB. An oversized line closes the connection. Tool calls run one at a time in a separate Node process with a 35 second limit, a 256 MiB old-space setting and 4 MiB of output. The heap setting is not an OS memory quota. Use integer timeoutMs values from 1 to 30000. Set STATEPROVE_MCP_ALLOW_LEAN=1 on the server only if you trust the local Lean installation and want certify_lean with verify:true. Use OS isolation for untrusted jobs and review generated code before execution.
