'use strict';

// Model each named promise as a single completion chosen from a finite alphabet.
// No application service is started, even during actor replay.
function prepareInvocations(machine, runtime, outcomes, delays = {}, step) {
  const alphabet = new Map();
  const mayStall = new Set();
  const actors = Object.create(null);
  function visit(node) {
    const calls = node.config.invoke ?? [];
    for (const [i, call] of (Array.isArray(calls) ? calls : [calls]).entries()) {
      const { src } = call;
      const id = call.id ?? node.invoke[i].id;
      if (typeof id !== 'string' || !id || typeof src !== 'string' || !src ||
          call.onSnapshot || call.systemId || alphabet.has(id)) {
        throw new Error('Use a unique invoke id and a named src without onSnapshot or systemId');
      }
      const choices = outcomes && Object.hasOwn(outcomes, id) && outcomes[id];
      if (!Array.isArray(choices) || !choices.length) throw new Error('Missing invokeOutcomes for ' + id);
      alphabet.set(id, choices.map(choice => {
        if (!choice || Object.keys(choice).length !== 1) throw new Error('Expected one output, error or never for ' + id);
        // Silence is a possible absence of an event, never a synthetic transition.
        if (Object.hasOwn(choice, 'never') && choice.never === true) {
          mayStall.add(id);
          return null;
        }
        if (Object.hasOwn(choice, 'output')) {
          return { type: 'xstate.done.actor.' + id, actorId: id, output: choice.output };
        }
        if (Object.hasOwn(choice, 'error')) {
          return { type: 'xstate.error.actor.' + id, actorId: id, error: choice.error };
        }
        throw new Error('Unknown invoke outcome for ' + id);
      }).filter(Boolean));
      actors[src] = runtime.fromPromise(() => new Promise(() => {}));
    }
    for (const child of Object.values(node.states || {})) visit(child);
  }
  visit(machine.root);
  for (const id of Object.keys(outcomes || {})) {
    if (!alphabet.has(id)) throw new Error('Unknown invoke id: ' + id);
  }
  if (!delays || typeof delays !== 'object' || Array.isArray(delays)) {
    throw new Error('Expected invokeDelayMs keyed by invoke id');
  }
  const windows = new Map();
  for (const [id, delay] of Object.entries(delays)) {
    if (!alphabet.has(id) || mayStall.has(id)) {
      throw new Error('Expected a known invoke id without never for invokeDelayMs: ' + id);
    }
    const range = typeof delay === 'number' ? { min: delay, max: delay } : delay;
    if (!range || Object.keys(range).length !== 2 || !Object.hasOwn(range, 'min') ||
        !Object.hasOwn(range, 'max') || !Number.isSafeInteger(step) || step <= 0 ||
        ![range.min, range.max].every(ms => Number.isSafeInteger(ms) && ms > 0 && ms % step === 0) ||
        range.min > range.max) {
      throw new Error('Expected ordered positive multiples of timeStepMs for invokeDelayMs: ' + id);
    }
    windows.set(id, { min: range.min, max: range.max });
  }
  return { delays: windows, machine: alphabet.size ? machine.provide({ actors }) : machine, alphabet, mayStall };
}

function invocationState(snapshot, parent, event, alphabet, delays, elapsed = 0) {
  const remaining = new Map();
  if (snapshot.status === 'done') return { pending: [], remaining };
  const pending = Object.keys(snapshot.children).filter(id => {
    if (!alphabet.has(id)) throw new Error('Unsupported child actor ' + id);
    // Exit/re-entry creates a fresh child even if the configuration reuses its id.
    const fresh = snapshot.children[id] !== parent?.snapshot.children[id];
    if (!fresh && (!parent.pending.includes(id) || alphabet.get(id).includes(event))) return false;
    if (delays.has(id)) {
      const window = fresh ? delays.get(id) : parent.remaining.get(id);
      remaining.set(id, fresh ? window : {
        min: Math.max(0, window.min - elapsed), max: window.max - elapsed,
      });
    }
    return true;
  });
  return { pending, remaining };
}

function deadlineMs(remaining) {
  let limit = Infinity;
  for (const { max } of remaining.values()) limit = Math.min(limit, max);
  return limit;
}

// At a deadline, simultaneous timed responses can arrive in either order.
// Untimed inputs wait until all mandatory completions have been processed.
function canRespond(remaining, id, due) {
  return remaining.has(id) ? remaining.get(id).min === 0 : !due;
}

module.exports = { prepareInvocations, invocationState, deadlineMs, canRespond };
