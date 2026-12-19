# Explore promises, timers and actors

[日本語](xstate-async.md) · [Guides](index.en.md) · [Install](../README.md#run-from-source) · [Scope](compatibility.en.md)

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

## Explore success, failure and cancellation of a promise
```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-request.json
```
On a trusted file, the following commands print candidate exploration settings as JSON and check the inferred model.
```sh
node packages/cli/bin/stateprove.cjs infer-async examples/request-auto.ts > proposal.json
node packages/cli/bin/stateprove.cjs verify examples/request-auto.ts
```

`inferAsyncModel(machine)` assumes that each named invocation is a promise and proposes a success value of null, an error and no response.
For CJS input the events are names only. The time step is inferred from numeric `after` delays.
`exploreAsync(machine)` and `verify` for TypeScript return `UNKNOWN` while inferred assumptions remain, and report the result under those assumptions separately in
`modeledVerdict`. Check `unresolved` for child machines, dynamic delays and similar constructs.
After you review and edit the real response values, inputs and time step, save only the `options` of `proposal.json`
to a separate file and pass it to `--explore`. Only the stated scope is checked.
Top-level code and guards run when the file is loaded.

Use a named `src` and an `invoke.id` that is unique in the machine (XState generates one when it is omitted). For each ID, give the candidate outcomes, for example
`invokeOutcomes: { request: [{ output: 42 }, { error: "offline" }] }`.
Each invocation succeeds or fails at most once.
Leaving the state cancels pending work, and re-entering starts a new invocation even with the same ID.
In this example RETRY can be repeated after the 200 ms timeout, so the termination check returns
`NON_TERMINATING_CYCLE`.

Exploration and `replayOnActor` do not run the services. They deliver the result events to the parent machine.
Pass the same `invokeOutcomes` when you replay a saved trace with `replayExploration`.
The result covers only the given candidates and time step. It does not check the content of real service responses or
the internal state of child actors. `onSnapshot` and `systemId` are not supported.

### Nested context and final output

Values such as `{ cart: { items: [{ id: 1 }], coupon: null } }` are compared by structure.
Do not rely on object identity. Return new values when you update them.
Cyclic references, objects shared within one tree, sparse arrays, Date, Map,
accessors and property values of undefined give UNKNOWN. The final output itself may be omitted.

### Response time and timeout races

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-delay.json
```

With `timeStepMs: 10` and `invokeDelayMs: { request: 190 }`, the success or failure candidates are processed
190 ms after the invocation starts. The timeout of the example is 200 ms.
If the response takes 200 ms or 210 ms instead, the timeout cancels the work and
the success state cannot be reached. A retry measures again from its own start.

At the same instant, the virtual clock handles `after` first, then due responses, then external input.
Responses that become due at the same time are explored in both orders. This is a rule of the discrete-time model and
does not guarantee the order of a real event loop.

Write a range as `invokeDelayMs: { request: { min: 180, max: 210 } }`.
With `timeStepMs: 10` the candidates are 180, 190, 200 and 210 ms. Unless it is cancelled,
the invocation responds by the upper bound. In the example with a 200 ms timeout, success, failure and timeout
are each explored. The sample is `examples/xstate-window.json`.

Fixed delays and both ends of a range must be positive integer multiples of `timeStepMs`. Combining `{ never: true }`
with a delay for the same ID gives `UNKNOWN`. An ID without a delay can respond at any time,
as before. Pass the same time settings and outcome candidates when you replay.

### When no response arrives

```js
const result = exploreXState(machine, {
  events: [{ type: 'CANCEL' }],
  invokeOutcomes: { request: [{ output: 42 }, { never: true }] },
  checkTermination: true,
  replayOnActor: true,
});
```

Adding `{ never: true }` to the candidates also explores the case where the promise never responds.
Given alone, it produces no success or failure event. Without it the behavior is unchanged.

- `checkTermination` returns `FAILS / INVOCATION_STALLED` when there is no timer and every pending
  invocation may stay unanswered. An external CANCEL is not assumed to arrive.
- `checkDeadlock` alone does not report a stop while some external event can be accepted.
- `stalledInvocations` lists the waiting IDs and `trace` the path to that state.
  Actor replay confirms only that the waiting state is reached. An infinite wait is not replayed.

## Check after and retries

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-timeout.cjs --explore examples/xstate-timeout.json
```

In this example expired can be reached at 300 ms. Re-entering with RETRY every 200 ms resets the timer, so waiting can continue forever. The termination violation NON_TERMINATING_CYCLE is returned with exit code 1.

- timeStepMs is the size of a time step. When it is given, each exploration point can choose an external event or the passage of time. External events take no time. At a time boundary the due timers run in registration order before external input is accepted. Invariants are not evaluated in the middle of simultaneous firings. The verdict covers this discrete-time model.
- Delays must be positive safe integers and multiples of the step. Other delays give UNKNOWN. With an empty events array, only timers are explored and time advances to the next due timer.
- Time steps in trace and witness contain advanceMs and fired, the list of timer IDs that fired. With replayOnActor, every path is replayed on a real actor with a SimulatedClock, and replays records the state, variables and elapsed time. A mismatch of state, variables or execution status gives UNKNOWN / REPLAY_MISMATCH. Replay runs the real actions.
- To check a saved path from the API, use replayExploration(machine, result.trace, { input }). It compares the snapshot after each operation.

## Compatibility of the static check

Guards that read external variables, dynamic initial context, and a top-level final state combined with root transitions are NOT_SUPPORTED. With abstractEffects the overall verdict is UNKNOWN and the result of the abstracted model is in abstractResult. When actor replay is requested and the violation does not reproduce, the result is UNKNOWN / REPLAY_MISMATCH. Select abstraction explicitly when importing into the Playground.

## Liveness and weak fairness

`exploreXState` and the CLI's `--explore` accept the following property.

```json
{
  "events": [{"type":"RETRY"}],
  "timeStepMs": 10,
  "liveness": {"from":"error", "to":"ready", "withinMs":3000, "weakFairness":["RETRY","$time"]},
  "replayOnActor": true
}
```

Each time `from` is entered, every path must return to `to`. The oldest unmet request is kept.
Without `from`, `to` must be reached once from the initial state. If the source is never reached, the property holds vacuously.
`withinMs` is optional. It counts only virtual clock time and allows reaching `to` exactly at the deadline.
Maximal paths of stable states and enabled transitions are checked, and a stop, a missed deadline and an unmet cycle are distinguished.
`weakFairness` assumes that an event type (`$time` for the clock) that stays enabled forever on an infinite path
is not ignored forever. It does not cover intermittent enabling or fairness between payloads of the same type.
`checkTermination` checks every cycle independently. `cycleStart` in a counterexample is where the repetition starts.

## Explore a synchronous actor system

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-actors.cjs --explore examples/xstate-actors.json --actor-system
```

`exploreActorSystem(machine, options)` restarts real actors for every path.
**Use only trusted machines without side effects.** Actions run repeatedly.
Starting from an external event to the parent, it processes invoked child machines, spawnChild, stopChild, sendTo, sendParent,
onSnapshot and onDone in XState's synchronous delivery order. Each step records the delivery order in `messages` and
the children's states in `children`. After the queue is processed, `target`, `invariant` and
`checkDeadlock` (a non-final state where the parent accepts no external input) are checked.

Use stable IDs and deterministic transitions, and do not store actor references in context.
Arbitrary delivery orders, asynchronous services, timers and liveness are out of scope. When messages and internal transitions
together exceed `maxMessages` in one step (1000 by default), the result is UNKNOWN.

## Waiting for input and checking counterexamples

While a response deadline is being measured, time advances even if the machine has no timer. External input is optional.
`minEventDelayMs` is the shortest wait before the next input after start and after each external input.
`waitForInput: true` adds paths that let time pass without input outside deadlines.
Both require `timeStepMs`. To assume that time eventually passes, use weak fairness with
`$time`. `zeroTimeCycle` is true when the clock does not advance in the returned cycle.

Check a saved counterexample with `replayExploration(machine, result.trace, { ...options, expectedCode: result.code, cycleStart: result.cycleStart })`.
Passing the original events and time settings also checks the input candidates and the time step.
It compares the actor's real timer deliveries with the record and checks the closed cycle, unmet requests and weak fairness.
It does not re-check a proof that an exhaustive search found no counterexample.

## Finite models of asynchronous messages

`exploreMailboxes({ client, server }, { order: 'any', capacity: 8, delaySteps: 2, loss: true, duplicate: true, eventually: s => s.actors.client.value === 'ready' })`
explores delivery between fixed XState machines. Write a send action as XState's
`emit({ type: 'message', to: 'server', event: { type: 'REQUEST' } })`.
External input is `inputs: [{ to: 'client', event: { type: 'START' } }]`.
Existing sendTo actions are not converted automatically. Dynamically created children, real services and after are out of scope for this API.

The default is FIFO per destination, no delay, no loss and no duplication. delaySteps counts logical steps until a message can be delivered,
not real time. Paths that postpone delivery are also explored, and eventually assumes no
fairness. A message is duplicated at most once, and delivery to a finished destination is dropped.
Exceeding capacity across all queues gives UNKNOWN. checkDeadlock finds states where an unfinished actor remains and
no delivery, external input or clock step is possible.

## Check several temporal properties together

```js
exploreXState(machine, {
  events: [{type:'GO'}, {type:'RETRY'}],
  properties: {
    reachable: { EF: 'ready' },
    recoverable: { AG: { EF: 'ready' } },
    response: { response: ['error', 'ready'] },
    safe: { G: s => s.context.count >= 0 }
  }
})
```

Give `properties` on its own. Each formula is evaluated on one explored graph, and the result in the initial state
is returned in `checks`. When the graph is incomplete, the verdict is withheld. Final states are treated as self-loops.
Combine state names, pure functions returning booleans, not, and, or, and the CTL operators AX/EX, AF/EF, AG/EG and
AU/EU. and/or and until take arrays, and until takes the left condition, then the right.
LTL is a subset over all paths: X, F, G, U, GF and response (from each trigger, eventually a response),
with state predicates as arguments. General nested LTL, CTL with fairness and a counterexample per formula are not supported.

`liveness.strongFairness: ['GO']` on its own assumes that GO, when enabled infinitely often, is chosen infinitely often.
It also applies when GO is only intermittently enabled. It covers external event types and
`$time`. It can be combined with weak fairness, and cycle counterexamples are re-checked.
