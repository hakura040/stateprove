# Save and replay a counterexample

[日本語](traces.md) · [Guides](index.en.md) · [Scope](compatibility.en.md)

## Save a trace

Run each command separately from a trusted checkout after npm ci. Use a fresh output path. The first command exits 1 when it finds a violation.

~~~sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-request.json --trace-bundle > trace.json
~~~

## Verify the recorded path

~~~sh
node packages/cli/bin/stateprove.cjs verify-trace examples/xstate-request.cjs trace.json
~~~

Exit 0 confirms replay, 1 indicates a mismatch, and 2 indicates an input error. This checks one path. The digest covers the single machine file and recorded data, not transitive dependencies. Only replay trusted code.

## Inspect the timeline

~~~sh
node packages/cli/bin/stateprove.cjs examples/xstate-typed.ts --explore examples/xstate-typed.json --trace-html > trace.html
~~~

Open trace.html locally and inspect the event and context before the first violation. The file may contain confidential values. Keep a failing regression example alongside the fixed model and [check both in CI](ci.en.md).
