'use strict';
// @stateprove/xstate — Layer 3 XState v5 adapter for Stateprove.
const core = require('@stateprove/core');
const { xstateToIR } = require('./xstate-adapter.cjs');
const { parseExpr } = require('./expr-parser.cjs');
const { XStateActorStepEngine, createXStateActorStepEngineFactory } = require('./xstate-actor-engine.cjs');
const { xstateToDpp } = require('./xstate-to-dpp.cjs');

// Declarative assign helper so users can write pure-JS XState configs without requiring xstate at runtime
function assign(assignment) {
  return { type: 'assign', assignment };
}

function createXStateStepEngineFactory(machineOrConfig, opts = {}) {
  return factoryFor(machineOrConfig, xstateToIR(machineOrConfig, opts), opts);
}

function factoryFor(machineOrConfig, M, opts) {
  if (opts.replayOnActor && !machineOrConfig.config) {
    throw new core.Unsupported('replayOnActor requires an XState v5 machine');
  }
  if (opts.useRealActor && machineOrConfig && machineOrConfig.config) {
    return createXStateActorStepEngineFactory(machineOrConfig, M, opts.xstate);
  }
  return core.createIRStepEngineFactory(M, (exprText) => ({
    ast: parseExpr(exprText),
    ins: [],
    before: [],
  }));
}

function withActorReplay(result, machine, M, opts) {
  if (opts.abstractEffects) {
    return {
      result: 'UNKNOWN', model: M.name, code: 'ABSTRACT_MODEL',
      message: 'Only the abstract model was checked. Effects and transitions may have been omitted.',
      abstractResult: result,
    };
  }
  if (!opts.replayOnActor || result.result !== 'FAILS' || !result.replay?.length) return result;
  const actorReplay = replayStepsOnActor(machine, M, result.replay, opts.xstate);
  if (!actorReplay.failed || actorReplay.code !== result.code ||
      actorReplay.trace.length !== result.replay.length || actorReplay.trace.some(t => t.result.rejected)) {
    return { ...result, result: 'UNKNOWN', code: 'REPLAY_MISMATCH',
      message: 'XState did not reproduce the same failure at the expected step.', actorReplay };
  }
  return { ...result, actorReplay };
}

function proveXState(machineOrConfig, opts = {}) {
  try {
    const M = xstateToIR(machineOrConfig, opts);
    const factory = factoryFor(machineOrConfig, M, opts);
    const result = core.prove(M, factory, opts.proofEngine ? opts : { ...opts, quickConcrete: opts.quickConcrete ?? 'auto' });
    return withActorReplay(result, machineOrConfig, M, opts);
  } catch (e) {
    if (e instanceof core.Unsupported || (e && e.code === 'PROVE_NOT_SUPPORTED')) {
      return {
        result: 'NOT_SUPPORTED',
        model: (machineOrConfig && (machineOrConfig.id || (machineOrConfig.config && machineOrConfig.config.id))) || 'Machine',
        code: 'PROVE_NOT_SUPPORTED',
        message: e.detail || e.message,
      };
    }
    throw e;
  }
}

async function proveXStateAsync(machineOrConfig, opts = {}) {
  try {
    const M = xstateToIR(machineOrConfig, opts);
    const factory = factoryFor(machineOrConfig, M, opts);
    const result = await core.proveAsync(M, factory, opts.proofEngine ? opts : { ...opts, quickConcrete: opts.quickConcrete ?? 'auto' });
    return withActorReplay(result, machineOrConfig, M, opts);
  } catch (e) {
    if (e instanceof core.Unsupported || (e && e.code === 'PROVE_NOT_SUPPORTED')) {
      return {
        result: 'NOT_SUPPORTED',
        model: (machineOrConfig && (machineOrConfig.id || (machineOrConfig.config && machineOrConfig.config.id))) || 'Machine',
        code: 'PROVE_NOT_SUPPORTED',
        message: e.detail || e.message,
      };
    }
    throw e;
  }
}

// Replay a Stateprove counterexample directly on a real XState v5 createActor(machine)
function replayOnXStateActor(machine, replaySteps, xstateRuntime, options = {}) {
  return replayStepsOnActor(machine, xstateToIR(machine, options), replaySteps, xstateRuntime);
}

function replayStepsOnActor(machine, M, replaySteps, xstateRuntime) {
  const factory = createXStateActorStepEngineFactory(machine, M, xstateRuntime);
  const eng = factory.createSession();
  const trace = [];
  try {
    for (const st of replaySteps || []) {
      let r;
      if (st.op === 'start') r = eng.start(st.inputs || {});
      else if (st.op === 'dispatch') {
        const event=M.events.find(e=>e.name===st.event);
        const fields=new Set(event?.parameters.map(p=>p.name));
        const args=fields.size ? require('./event-parameters.cjs').checkedArgs(st.args??{},fields) : st.args??{};
        r=eng.dispatch(st.event,args);
      }
      else if (st.op === 'setInputs') r = eng.setInputs(st.inputs || {});
      else if (st.op === 'advance') r = eng.advance(st.d);
      else continue;
      trace.push({ step: st, result: r, snapshot: eng.snapshot() });
      if (!r.ok && !r.rejected) return { failed: true, code: r.code, message: r.message, trace };
    }
    return { failed: false, trace };
  } finally {
    eng.actor?.stop();
  }
}

module.exports = {
  ...require('./regression.cjs'),
  exploreXState: require('./explore.cjs').exploreXState,
  replayExploration: require('./explore.cjs').replayExploration,
  minimizeCounterexample: require('./explore.cjs').minimizeCounterexample,
  ...require('./network.cjs'),
  ...require('./parallel.cjs'),
  ...require('./async-model.cjs'),
  ...require('./actor-system.cjs'),
  ...require('./mailbox.cjs'),
  xstateToIR,
  createXStateStepEngineFactory,
  createXStateActorStepEngineFactory,
  XStateActorStepEngine,
  proveXState,
  proveXStateAsync,
  replayOnXStateActor,
  xstateToDpp,
  assign,
  parseExpr,
};
