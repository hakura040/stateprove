'use strict';

// Only propose a search order. Neither the fold nor timer density is a proof.
function timerPlan(M, Em, remaining) {
  const n = M.states.length, timers = Em.timers.length;
  if (M.timers && require('./proof-shapes.cjs').chain(M,Em,remaining)) return 'slot';
  if (remaining < 10000 || Em.bigStep || Em.hasReal || Em.accel?.loops.length ||
      n < 40 || n > 256 || timers < 8) return null;
  const fold = require('./compose.cjs').fold(M);
  if (fold?.classes.some(group => group.length >= 8)) return 'compose';
  if (timers * 4 >= n) return 'slot';
  // CP.run takes the slice path only when there is no repeated shape.
  // Single writers estimate locality, not independence: reads can cross parts.
  if (fold || remaining < 30000) return null;
  const {comp, writers} = require('./compose-slice.cjs').make({}).parts(M);
  if (comp.length < 8 || comp.length > 64) return null;
  const owners = new Set();
  for (const sources of writers.values()) {
    if (sources.size !== 1 || sources.has('')) return null;
    owners.add(sources.values().next().value);
  }
  return owners.size === comp.length ? 'slice' : null;
}
module.exports = {timerPlan};
