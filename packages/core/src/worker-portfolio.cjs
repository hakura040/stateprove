'use strict';
// Browser Web Worker portfolio strategy (docs/architecture.md Section 7).
// Chooses sequential vs 1+1 parallel (ic3ia + concrete) based on hardwareConcurrency,
// and terminates auxiliary workers immediately on Phase 1 proof.

function choosePortfolioStrategy(hardwareConcurrency, coreLimit) {
  const available = Number(hardwareConcurrency) || 2;
  // Browsers can supply the same planning budget explicitly. The generated
  // WorkerPortfolio machine still owns the worker lifecycle.
  const limit = coreLimit ?? Number(typeof process !== 'undefined' && process.env?.SML_PORTFOLIO_CORES);
  const cores = Number.isSafeInteger(limit) && limit >= 2 ? Math.min(available, limit) : available;
  if (cores <= 2) {
    return { mode: 'sequential', workers: ['ic3ia'], disableStallProbe: false, concreteLassoMs: 400 };
  }
  if (cores <= 5) {
    return { mode: 'parallel-1+1', workers: ['ic3ia', 'concrete'], staggerMs: 150, auxBudgetMs: 1800, disableStallProbe: true, concreteLassoMs: 400 };
  }
  return { mode: 'parallel-1+1+bmc', workers: ['ic3ia', 'concrete', 'bmc'], staggerMs: 150, bmcDelayMs: 1000, auxBudgetMs: 2000, disableStallProbe: true, concreteLassoMs: 400 };
}

function createBlobWorkerUrl(workerSource) {
  if (typeof Blob === 'undefined' || typeof URL === 'undefined' || typeof URL.createObjectURL !== 'function') {
    throw new Error('Blob Web Workers are only available in browser environments');
  }
  const blob = new Blob([workerSource], { type: 'application/javascript' });
  return URL.createObjectURL(blob);
}

// Auxiliary BMC never certifies safety. shallow returns only failures replayed
// by the concrete step engine. Leave real arithmetic to the primary prover.
function quickBmc(M, factory, {budgetMs = 2000} = {}) {
  const unknown = {model:M.name, method:'bmc', result:'UNKNOWN'};
  if (!Number.isSafeInteger(budgetMs) || budgetMs <= 0) return unknown;
  const deadline = Date.now() + budgetMs;
  const E = require('./smt-encoder.cjs').encoder(M,{math:true});
  if (E.hasReal) return unknown;
  const hit = require('./bmc-and-runners.cjs').shallow(factory,M,E,{deadline,K:30});
  if (!hit?.failed || !hit.steps?.length || hit.code === 'EVAL_NON_FINITE' ||
      hit.code === 'EVAL_OVERFLOW') return unknown;
  return {...unknown,result:'FAILS',replay:hit.steps,code:hit.code,message:hit.message};
}

const { WorkerPortfolioMachine } = require('./worker-portfolio-machine.cjs');

// Thin C5 adapter over SML-generated WorkerPortfolioMachine (design/sml/model/WorkerPortfolio.dpp).
// All portfolio lifecycle decisions live in the model; side effects are keyed by fired transition.
function createPortfolioController(hooks = {}) {
  const machine = new WorkerPortfolioMachine();
  machine.start();
  const send = (ev, args = {}) => machine.dispatch(ev, args);
  const call = (fn, payload) => { if (typeof fn === 'function') fn(payload); };

  function handle(ev, args = {}, payload) {
    const r = send(ev, args);
    if (!r.ok) return { ok: false, code: r.code, state: machine.state };
    for (const tr of r.fired || []) {
      switch (tr) {
        case 'StartSequential':
          call(hooks.onStartPrimary, payload);
          break;
        case 'StartParallel':
          call(hooks.onStartPrimary, payload);
          call(hooks.onStartAux, payload);
          break;
        case 'SpawnBmc':
          call(hooks.onSpawnBmc, payload);
          break;
        case 'Phase1Primary':
          call(hooks.onPhase1, payload);
          break;
        case 'Phase1Parallel':
          call(hooks.onStopAux, payload);
          call(hooks.onPhase1, payload);
          break;
        case 'AuxConcreteDone':
          call(hooks.onAuxDone, { isBmc: false, payload });
          break;
        case 'AuxBmcDone':
          call(hooks.onAuxDone, { isBmc: true, payload });
          break;
        case 'AuxFails':
          call(hooks.onStopAll, payload);
          call(hooks.onSettled, payload);
          break;
        case 'PrimaryResult':
          call(hooks.onStopAll, payload);
          call(hooks.onSettled, payload);
          break;
        case 'Cancel':
          call(hooks.onStopAll, payload);
          call(hooks.onCancelled, payload);
          break;
        case 'Fail':
          call(hooks.onStopAll, payload);
          call(hooks.onFailed, payload);
          break;
        case 'ResetSettled':
        case 'ResetCancelled':
        case 'ResetFailed':
          call(hooks.onReset, payload);
          break;
      }
    }
    return { ok: true, fired: r.fired, state: machine.state };
  }

  return {
    start: (hasAux, payload) => handle('START', { hasAux: !!hasAux }, payload),
    spawnBmc: (payload) => handle('SPAWN_BMC', {}, payload),
    phase1Proved: (payload) => handle('PHASE1_PROVED', {}, payload),
    primaryResult: (payload) => handle('PRIMARY_RESULT', {}, payload),
    auxFails: (payload) => handle('AUX_FAILS', {}, payload),
    auxDone: (isBmc, payload) => handle('AUX_DONE', { isBmc: !!isBmc }, payload),
    cancel: (payload) => handle('CANCEL', {}, payload),
    error: (payload) => handle('ERROR', {}, payload),
    reset: (payload) => handle('RESET', {}, payload),
    get state() { return machine.state; },
    get flags() { return { ...machine.v }; },
  };
}

module.exports = { choosePortfolioStrategy, createBlobWorkerUrl, quickBmc, createPortfolioController };
