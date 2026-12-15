'use strict';

// XState v5 exposes after scheduling and cancellation as pure transition effects.
// Map insertion order breaks ties, just like SimulatedClock in XState 5.33.5.
function applyEffects(timers, effects, step, alphabet) {
  for (const { type, params } of effects) {
    if ((type === 'xstate.spawnChild' || type === 'xstate.stopChild') && alphabet?.has(params?.id)) continue;
    if (step && type === 'xstate.cancel' && params?.sendId?.startsWith('xstate.after.')) {
      timers.delete(params.sendId);
    } else if (step && type === 'xstate.raise' && params?.id?.startsWith('xstate.after.') &&
               params.event?.type === params.id) {
      const { id, delay } = params;
      if (!Number.isSafeInteger(delay) || delay <= 0 || delay % step !== 0) {
        throw new Error('after delay must be a positive multiple of timeStepMs: ' + id);
      }
      if (timers.has(id)) throw new Error('Duplicate active timer: ' + id);
      timers.set(id, delay);
    } else {
      throw new Error('Unsupported external action: ' + type);
    }
  }
}

function tick(runtime, machine, node, step, timerOnly, alphabet) {
  const timers = new Map(node.timers);
  let advanceMs = step;
  if (timerOnly) {
    advanceMs = Math.min(...timers.values());
    // Skip idle time, but explore every grid point in an open window.
    for (const { min } of node.remaining.values()) advanceMs = Math.min(advanceMs, min || step);
  }
  let snapshot = node.snapshot;
  const fired = [];
  for (const [id, remaining] of timers) timers.set(id, remaining - advanceMs);
  // An earlier transition can cancel another timer due on the same tick.
  for (const [id, remaining] of timers) {
    if (remaining !== 0) continue;
    timers.delete(id);
    fired.push(id);
    const [next, effects] = runtime.transition(machine, snapshot, { type: id });
    snapshot = next;
    applyEffects(timers, effects, step, alphabet);
    if (snapshot.status === 'done') break;
  }
  return { snapshot, timers, action: { event: null, advanceMs, fired } };
}

module.exports = { applyEffects, tick };
