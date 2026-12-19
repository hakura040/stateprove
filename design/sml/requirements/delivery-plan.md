## PLAN-1 Delivery search selection

Select breadth-first search for general inputs. A finite batch with enough
interchangeable deliveries may use reduced search. A completed reduced
search terminates the plan. On excessive work, an inconclusive result or
failed validation, restart breadth-first search once from the original input.
Never combine partial search results. Ignore duplicate plans and late results.

## PLAN-2 Shallow counterexamples

Before reduction, inspect the initial state and enabled one-step representatives
within the configured bounds. Only a replayed violation ends the probe.
A miss must continue to reduction. A probe alone cannot establish safety.
