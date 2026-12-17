'use strict';
// Real XState v5 Actor + SimulatedClock StepEngine wrapper for Stateprove.
// Replays counterexamples directly on the real XState v5 runtime.
const { evalExpr } = require('@stateprove/core/ir-stepper');

function stateValueToPath(rootName, value) {
  if (typeof value === 'string') return rootName + '.' + value;
  if (value && typeof value === 'object') {
    const entries = Object.entries(value);
    if (entries.length === 1) {
      const [k, v] = entries[0];
      return stateValueToPath(rootName + '.' + k, v);
    }
  }
  return rootName;
}

class XStateActorStepEngine {
  constructor(machine, M, { createActor, SimulatedClock }) {
    this.machine = machine;
    this.M = M;
    this.createActor = createActor;
    this.SimulatedClock = SimulatedClock;
    this.statesByName = new Map(M.states.map((s) => [s.name, s]));
    this.clock = null;
    this.actor = null;
    this.logicalTime = 0;
  }

  _ancestors(leafState) {
    const out = [];
    for (let s = this.statesByName.get(leafState); s; s = s.parent ? this.statesByName.get(s.parent) : null) out.push(s);
    return out;
  }

  _checkInvariants(snap) {
    const env = { vars: snap.variables, inputs: snap.inputs, consts: {}, params: {} };
    for (const st of this._ancestors(snap.leafState).reverse()) {
      if (st.invariant && !evalExpr(st.invariant, env)) {
        return { ok: false, code: 'INVARIANT_VIOLATION', message: 'Invariant violated in state ' + st.name };
      }
    }
    return { ok: true };
  }

  start() {
    this.clock = new this.SimulatedClock();
    this.logicalTime = 0;
    this.actor?.stop();
    const clock = this.clock;
    const pending = this.pending = new Map();
    this.actor = this.createActor(this.machine, { clock: {
      setTimeout(fn, delay) {
        const id = clock.setTimeout(() => {
          pending.delete(id);
          fn();
        }, delay);
        pending.set(id, clock.now() + delay);
        return id;
      },
      clearTimeout(id) {
        pending.delete(id);
        clock.clearTimeout(id);
      },
    } });
    this.runtimeError = null;
    this.actor.subscribe({error: error => {
      this.runtimeError = {ok:false, code:'RUNTIME_ERROR', message:String(error?.message ?? error)};
    }});
    try {
      this.actor.start();
      if (this.runtimeError) return this.runtimeError;
    } catch (e) {
      const msg = e && e.message ? e.message : String(e);
      const isLoop = /infinite|microstep|maximum call stack/i.test(msg);
      return { ok: false, code: isLoop ? 'MICROSTEP_LIMIT' : 'RUNTIME_ERROR', message: msg };
    }
    const snap = this.snapshot();
    const inv = this._checkInvariants(snap);
    if (!inv.ok) return { ...inv, state: snap.leafState };
    return { ok: true, code: 'OK', state: snap.leafState };
  }

  dispatch(event, args = {}) {
    if (Object.hasOwn(args || {}, 'type') && args.type !== event) {
      return {ok:false, rejected:true, code:'EVENT_TYPE_MISMATCH'};
    }
    const before = this.actor.getSnapshot();
    const canHandle = typeof before.can === 'function' ? before.can({ type: event, ...(args || {}) }) : true;
    if (!canHandle) {
      return { ok: false, rejected: true, code: 'EVENT_UNHANDLED', state: this.snapshot().leafState };
    }
    try {
      this.actor.send({ type: event, ...(args || {}) });
      if (this.runtimeError) return this.runtimeError;
    } catch (e) {
      const msg = e && e.message ? e.message : String(e);
      const isLoop = /infinite|microstep|maximum call stack/i.test(msg);
      return { ok: false, code: isLoop ? 'MICROSTEP_LIMIT' : 'RUNTIME_ERROR', message: msg };
    }
    const snap = this.snapshot();
    const inv = this._checkInvariants(snap);
    if (!inv.ok) return { ...inv, state: snap.leafState };
    return { ok: true, code: 'OK', state: snap.leafState };
  }

  setInputs() {
    return { ok: true, code: 'OK', state: this.snapshot().leafState };
  }

  advance(duration) {
    if (!Number.isSafeInteger(duration) || duration < 0) return { ok: false, rejected: true, code: 'INVALID_DURATION' };
    const end = this.logicalTime + duration;
    if (!Number.isSafeInteger(end)) return { ok:false, rejected:true, code:'INVALID_DURATION' };
    // Advance to each deadline so a newly scheduled timeout starts at its true time.
    let steps = 0;
    do {
      if (++steps > 10000) return {ok:false, rejected:true, code:'TIMER_STEP_LIMIT'};
      let next = end;
      for (const due of this.pending.values()) if (due < next) next = due;
      this.clock.increment(next - this.logicalTime);
      if (this.runtimeError) return this.runtimeError;
      this.logicalTime = next;
      const snap = this.snapshot();
      const inv = this._checkInvariants(snap);
      if (!inv.ok) return { ...inv, state: snap.leafState };
    } while (this.logicalTime < end);
    return { ok:true, code:'OK', state:this.snapshot().leafState };
  }

  snapshot() {
    const s = this.actor.getSnapshot();
    const leafState = stateValueToPath(this.M.name, s.value);
    const variables = s.context && typeof s.context === 'object' ? { ...s.context } : {};
    return {
      leafState,
      state: leafState,
      logicalTime: this.logicalTime,
      variables,
      values: variables,
      inputs: {},
      timers: {},
    };
  }
}

function createXStateActorStepEngineFactory(machine, M, xstateRuntime) {
  const rt = xstateRuntime || (() => {
    try { return require('xstate'); } catch { return null; }
  })();
  if (!rt || typeof rt.createActor !== 'function' || typeof rt.SimulatedClock !== 'function') {
    throw new Error('xstate v5 (createActor, SimulatedClock) is required for XStateActorStepEngine');
  }
  return {
    createSession() {
      return new XStateActorStepEngine(machine, M, rt);
    },
  };
}

module.exports = { XStateActorStepEngine, createXStateActorStepEngineFactory, stateValueToPath };
