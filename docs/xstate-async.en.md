# Explore promises, timers and actors

[日本語](xstate-async.md) · [Guides](index.en.md) · [Scope](compatibility.en.md)

## Can retries prevent a timeout?

From a trusted checkout after npm ci, run the [request model](../examples/xstate-timeout.cjs) with its [clock settings](../examples/xstate-timeout.json).

~~~sh
node packages/cli/bin/stateprove.cjs examples/xstate-timeout.cjs --explore examples/xstate-timeout.json
~~~

Expect FAILS with NON_TERMINATING_CYCLE (exit 1). The 300 ms deadline can be restarted by RETRY. Inspect the cycle before changing the rule. If a total deadline is required, model a deadline that survives re-entry or limit retries.

## Represent external work

Use [request options](../examples/xstate-request.json) to supply outcomes. A promise with no response must be represented explicitly. An assumed delay bound changes the question. Replay exercises the modeled event schedule and cannot establish that the external provider meets that bound.

## Multiple actors

Use the [actor example](../examples/xstate-actors.cjs) with [its events](../examples/xstate-actors.json) for v5. For v6 systemTransition, delivery order and fairness, see the [v6 guide](xstate-v6.en.md). [Save a trace](traces.en.md) before changing a model.
