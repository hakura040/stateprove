'use strict';

// A provider owns its solver, encoder and certificate checker as a unit.
const orchestrator = require('./orchestrator.cjs');
const PROOF_API_VERSION = 1;
const IR_VERSION = 1;
const builtinProofEngine = Object.freeze({
  apiVersion: PROOF_API_VERSION,
  irVersion: IR_VERSION,
  id: 'stateprove',
  prove: orchestrator.prove,
  proveAsync: orchestrator.proveAsync,
  proveProperty: orchestrator.proveProperty,
});

function contractError(message) {
  return Object.assign(new TypeError(message), { code: 'INCOMPATIBLE_PROOF_ENGINE' });
}

function select(options, method) {
  const { proofEngine = builtinProofEngine, ...rest } = options;
  if (!proofEngine || proofEngine.apiVersion !== PROOF_API_VERSION ||
      proofEngine.irVersion !== IR_VERSION || typeof proofEngine.id !== 'string' ||
      !proofEngine.id.trim() || typeof proofEngine[method] !== 'function') {
    throw contractError('Expected proof API v1, IR v1, engine id and ' + method);
  }
  return { engine: proofEngine, rest };
}

const verdicts = new Set([
  'PROVED', 'PROVED_EXACT_REALS', 'FAILS', 'UNKNOWN', 'NOT_SUPPORTED',
  'NOT_CERTIFIED', 'NOT_CONFIRMED', 'FAILS_BEYOND_DEPTH',
]);

function checked(engine, model, result, property) {
  if (engine === builtinProofEngine) return result;
  if (!result || typeof result.then === 'function' ||
      !(verdicts.has(result.result) || (property && result.result === 'VACUOUS'))) {
    throw contractError(engine.id + ' returned an invalid verdict');
  }
  if (property) {
    if (result.property !== property.id) throw contractError('Property id mismatch');
  } else {
    if (result.model !== model.name) throw contractError('Model name mismatch');
    if (result.result === 'FAILS' && !result.replay?.length) {
      throw contractError('Missing counterexample replay');
    }
    if (result.replay !== undefined && !Array.isArray(result.replay)) {
      throw contractError('Invalid counterexample replay');
    }
  }
  return result;
}

// Adapters request automatic selection. Explicit booleans override size only.
// See benchmarks/capacity/branching.cjs for the smaller, dense model case.
function shouldSearch(model, setting) {
  if (setting !== 'auto') return setting === true;
  const n = model.states.length;
  return (model.events.length >= 4 && model.transitions.some(t => t.guard)) ||
    model.events.some(e=>e.parameters.some(p=>p.type==='int')) || n >= 32 || (n >= 16 && model.transitions.length >= 64);
}

// Probe long runs without enumerating every history. Both trials use fresh
// sessions. Never infer safety, minimality or reachability from a partial run.
function sequenceFailure(model, factory, deadline, repeatOnly = false) {
  const { replayPath } = require('./concrete-search.cjs');
  const depth = repeatOnly ? 2048 : Math.min(128, model.states.length);
  // Preserve the single-event probes first. Try both phases of each
  // alternating pair under the same deadline (at most 4 + 12 trials).
  const names = model.events.filter(e => !e.parameters.length).slice(0, 4).map(e => e.name);
  const patterns = names.map(name => [name]);
  for (const a of names) for (const b of names) if (a !== b) patterns.push([a,b]);
  function* candidates() {
    if (repeatOnly) {
      for (const name of names) yield {pattern:[name], limit:depth, guided:false};
      return;
    }
    const { guardPaths } = require('./guard-paths.cjs');
    for (const path of guardPaths(model,deadline)) yield {pattern:path, limit:path.length, guided:true};
    for (const pattern of patterns) yield {pattern, limit:depth, guided:false};
  }
  for (const {pattern,limit,guided} of candidates()) {
    if (Date.now() >= deadline) break;
    const path = [];
    function* operations() {
      while (path.length < limit && Date.now() < deadline) {
        const item = pattern[path.length % pattern.length];
        const op = typeof item === 'string' ? { kind:'dispatch', event:item, arguments:{} } : item;
        path.push(op);
        yield op;
      }
    }
    const trial = replayPath({ createSession: () => factory.createSession({ fast: true }) }, operations());
    if (!trial.failed || !(repeatOnly ? ['INVARIANT_FALSE','INVARIANT_VIOLATION','EVAL_NON_FINITE'] : ['INVARIANT_FALSE','INVARIANT_VIOLATION','EVAL_OVERFLOW']).includes(trial.code) ||
        !trial.steps.slice(1,-1).every(s => s.ok)) continue;
    const check = replayPath(factory, path);
    if (check.failed && check.code === trial.code && check.steps.length === trial.steps.length &&
        check.steps.slice(1,-1).every(s => s.ok)) {
      return { result:'FAILS', method:'concrete', model:model.name, code:check.code,
        message:check.message, replay:check.steps,
        ...(check.code === 'EVAL_OVERFLOW' ? { overflow:{result:'FOUND',expressions:'Safe integer overflow reproduced on replay'} } : {}),
        concrete:{ operations:path.length, meaning:guided ? 'Guard-directed path replayed on a fresh session' : 'Periodic event sequence replayed on a fresh session' } };
    }
  }
}

// Shared by the v6 TypeScript adapter and the built-in v5/DPP portfolio.
function probeConcrete(model,factory,{budgetMs, guided=true}) {
  if (!Number.isSafeInteger(budgetMs) || budgetMs<0) throw new RangeError('Invalid probe budget');
  const start = Date.now();
  const split = guided && budgetMs >= 50;
  const hit = orchestrator.quickConcrete(model,factory,{
    budgetMs: split ? Math.floor(budgetMs/2) : budgetMs,
  });
  if (!split || hit.result !== 'UNKNOWN') return hit;
  // Exhausted, parameter-free BFS already covered the guided sequences.
  // Hand back UNKNOWN so the proof engine still checks safety.
  const graph = hit.concrete;
  if (graph?.complete && graph.states > 0 && !graph.valuesCut &&
      !model.values.some(v => v.storage === 'input') && !model.timers?.length &&
      model.events.every(e => !e.parameters.length)) return hit;
  const candidate = sequenceFailure(model,factory,start+budgetMs);
  return candidate ? {...candidate, ms:Date.now()-start} : {...hit, ms:Date.now()-start};
}

// Only the built-in engine can validate this shortcut. A miss never proves safety.
function run(engine, method, model, factory, options) {
  const { timeoutMs = 120000 } = options;
  if (engine !== builtinProofEngine) return engine[method](model, factory, options);
  const reals = require('./uses-reals.cjs')(model);
  const numericProbe = reals && options.binary64 !== false && options.quickConcrete !== false;
  if ((!numericProbe && !shouldSearch(model, options.quickConcrete)) ||
      (options.solver && options.solver !== 'own') || options.skipOverflow ||
      options.ablation || options.useRealActor || options.abstractEffects ||
      options.onPhase1 || options.onPhase1Proved || options.onStuck ||
      !Number.isSafeInteger(timeoutMs) || timeoutMs < 100 || (reals && !numericProbe)) {
    return engine[method](model, factory, options);
  }
  // A branching graph with many mutable fields can retain exponentially
  // many histories. Keep a short probe for shallow bugs, then give IC3 time.
  const shortProbe = options.quickConcrete === 'auto' &&
    model.transitions.length > model.states.length &&
    model.values.filter(v => v.storage === 'var').length >= 8;
  const start = Date.now();
  let deferred;
  try {
    const budget = Math.min(shortProbe ? 75 : 200, Math.floor(timeoutMs / 10));
    const projected = model.states.length >= 32 && model.timers?.length >= 4 && timeoutMs >= 1000
      ? orchestrator.quickConcrete(model, factory, {budgetMs:Math.min(500, Math.floor(timeoutMs / 10)), byLeaf:options.experimentalProjection !== false ? 'dependencies' : true})
      : null;
    let hit = projected?.result === 'FAILS' ? projected : numericProbe
      ? orchestrator.quickConcrete(model, factory, {budgetMs:Math.min(80,budget)})
      : probeConcrete(model,factory,{budgetMs:budget,
      guided: shortProbe || model.events.some(e=>e.parameters.length) ||
        model.transitions.some(t=>t.guard) });
    // Repeated multiplication can overflow binary64 far beyond BFS depth.
    // A runtime failure is reported only after a second replay.
    if (numericProbe && hit.result === 'UNKNOWN' && timeoutMs >= 2000 &&
        model.transitions.some(t => t.action?.statements?.some(s => s.expression?.operator === '*'))) {
      const witness = sequenceFailure(model, factory, start + Math.min(1000, Math.floor(timeoutMs / 4)), true);
      if (witness) hit = {...witness, reals:true, binary64:{found:true, by:'concrete',
        operations:witness.replay.length-1}};
    }
    if (hit.result === 'FAILS' && hit.replay?.length &&
        ['INVARIANT_FALSE', 'INVARIANT_VIOLATION', 'EVAL_OVERFLOW', 'EVAL_NON_FINITE'].includes(hit.code)) {
      // Preserve proveCore's support and resource checks before accepting a witness.
      const encoded = require('./smt-encoder.cjs').encoder(model, { math: true });
      const evaluations = require('./bounds-analysis.cjs').evaluationBound(model);
      if ((!encoded.hasReal || hit.binary64?.found) && evaluations.bound <= evaluations.limit) {
        // Symbolic start inputs can provide a shorter witness than a
        // sequence of input writes. Keep the confirmed trace as a fallback.
        if (numericProbe && hit.replay.filter(s => s.op === 'setInputs').length > 1) deferred = hit;
        else return { ...hit, solver: 'own (concrete)', evaluations, ms: Date.now() - start };
      }
    }
  } catch (error) {
    if (!(error instanceof require('./smt-encoder.cjs').Unsupported)) throw error;
  }
  const elapsed = Date.now() - start;
  const result = engine[method](model, factory, { ...options, timeoutMs: Math.max(1, timeoutMs - elapsed) });
  const timed = r => deferred && r.result !== 'FAILS' && r.result !== 'NOT_SUPPORTED'
    ? {...deferred, solver:'own (concrete)', ms:Date.now()-start}
    : {...r, ms:Date.now()-start};
  return method === 'proveAsync' ? result.then(timed) : timed(result);
}

function prove(model, factory, options = {}) {
  const { engine, rest } = select(options, 'prove');
  return checked(engine, model, run(engine, 'prove', model, factory, rest));
}

async function proveAsync(model, factory, options = {}) {
  const { engine, rest } = select(options, 'proveAsync');
  return checked(engine, model, await run(engine, 'proveAsync', model, factory, rest));
}

function proveProperty(model, factory, property, options = {}) {
  const { engine, rest } = select(options, 'proveProperty');
  return checked(engine, model, engine.proveProperty(model, factory, property, rest), property);
}

module.exports = { probeConcrete, PROOF_API_VERSION, IR_VERSION, builtinProofEngine, prove, proveAsync, proveProperty };
