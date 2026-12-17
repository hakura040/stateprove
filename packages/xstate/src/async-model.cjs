'use strict';
const { exploreXState } = require('./explore.cjs');

// Treat named invocations with completion handlers as *candidate* promises.
// These are assumptions to review; XState doesn't expose a promise brand.
function inferAsyncModel(machine, overrides = {}) {
  const services = [];
  const delays = new Set();
  const external = new Set();
  const unresolved = [];
  const generated = [];
  const outcomes = new Map(Object.entries(overrides.invokeOutcomes || {}));
  function visit(node) {
    for (const type of node.transitions.keys()) {
      if (type.startsWith('xstate.')) continue;
      if (!type.includes('*')) external.add(type);
      else if (!overrides.events) unresolved.push({ state: node.id, reason: 'wildcard-event' });
    }
    for (const timer of node.after || []) {
      if (Number.isSafeInteger(timer.delay) && timer.delay > 0) delays.add(timer.delay);
      else unresolved.push({ state: node.id, reason: 'dynamic-delay' });
    }
    const raw = node.config.invoke ?? [];
    for (const [i, call] of (Array.isArray(raw) ? raw : [raw]).entries()) {
      const id = call.id ?? node.invoke[i].id;
      const src = call.src;
      if (typeof src !== 'string' || call.onSnapshot || call.systemId ||
          machine.implementations.actors[src]?.__xstatenode) {
        unresolved.push({ id, state: node.id, reason: 'not-a-named-promise' });
        continue;
      }
      services.push({ id, src, state: node.id, onDone: !!call.onDone, onError: !!call.onError });
      if (!outcomes.has(id)) {
        const candidates = [{ output: null }, { error: 'sample-error' }];
        if (!Object.hasOwn(overrides.invokeDelayMs || {}, id)) candidates.push({ never: true });
        outcomes.set(id, candidates);
        generated.push(id);
      }
    }
    Object.values(node.states).forEach(visit);
  }
  visit(machine.root);
  for (const delay of Object.values(overrides.invokeDelayMs || {})) {
    for (const n of typeof delay === 'number' ? [delay] : [delay?.min, delay?.max]) {
      if (Number.isSafeInteger(n) && n > 0) delays.add(n);
    }
  }
  const options = { ...overrides, events: overrides.events ?? [...external].map(type => ({ type })),
    invokeOutcomes: Object.fromEntries(outcomes) };
  const assumptions = [];
  if (generated.length) assumptions.push('sampled-promise-outcomes');
  if (!overrides.events && external.size) assumptions.push('type-only-events');
  if (options.timeStepMs == null && delays.size) {
    const gcd = (a,b) => b ? gcd(b, a % b) : a;
    options.timeStepMs = [...delays].reduce(gcd, 100);
    assumptions.push('inferred-time-grid');
  }
  if (!options.invariant && !options.target && !options.properties && !options.liveness &&
      !options.checkTermination && !options.checkDeadlock) options.checkDeadlock = true;
  return { options, generated, services, unresolved, assumptions, timers: [...delays] };
}

function exploreAsync(machine, overrides = {}) {
  const proposal = inferAsyncModel(machine, overrides);
  const result = exploreXState(machine, proposal.options);
  const { options, ...summary } = proposal;
  result.asyncModel = summary;
  result.coverage.assumptions.push(...proposal.assumptions);
  if (proposal.assumptions.length || proposal.unresolved.length) {
    if (result.result !== 'UNKNOWN') {
      result.modeledVerdict = { result: result.result, code: result.code };
      result.result = 'UNKNOWN';
      result.code = result.coverage.inconclusiveReason = 'REVIEW_ASYNC_MODEL';
    }
    result.coverage.exhaustive = false;
  }
  return result;
}
module.exports = { inferAsyncModel, exploreAsync };

// Sample a deadline boundary for explicitly modeled promises. The underlying
// explorer handles ties, cancellation and actor replay. No real I/O is run.
function exploreDeadlineRaces(machine, options, {ids, deadlineMs, maxScenarios=27, includeStalls=false}) {
  const step=options.timeStepMs;
  if (typeof includeStalls!=='boolean' || !Number.isSafeInteger(step) || step<=0 || !Number.isSafeInteger(deadlineMs) ||
      deadlineMs<=step || deadlineMs%step || !Number.isSafeInteger(deadlineMs+step) ||
      !Number.isSafeInteger(maxScenarios) || maxScenarios<1 || maxScenarios>81 ||
      !Array.isArray(ids) || !ids.length || ids.length>4 || new Set(ids).size!==ids.length ||
      !Array.isArray(options.events) || !options.invariant || options.properties || options.target)
    throw new TypeError('Expected explicit events, invariant, positive grid and 1–4 distinct service IDs');
  const services=new Set(inferAsyncModel(machine,options).services.map(s=>s.id));
  for(const id of ids) {
    if(!services.has(id) || !Object.hasOwn(options.invokeOutcomes??{},id) ||
        !Array.isArray(options.invokeOutcomes[id]) || !options.invokeOutcomes[id].length ||
        options.invokeOutcomes[id].some(o=>o.never)) throw new TypeError('Explicit response outcomes required');
  }
  const scenarios=[];
  const offsets=includeStalls?[0,-step,step,null]:[0,-step,step];
  const total=offsets.length**ids.length;
  for(let i=0;i<Math.min(total,maxScenarios);i++) {
    // Start with the all-tied schedule so even a small budget tests the boundary.
    const invokeDelayMs={...options.invokeDelayMs},invokeOutcomes={...options.invokeOutcomes};
    const delays=Object.fromEntries(ids.map((id,j)=>{
      const offset=offsets[Math.floor(i/offsets.length**j)%offsets.length];
      if(offset===null) {
        delete invokeDelayMs[id];
        Object.defineProperty(invokeOutcomes,id,{value:[{never:true}],enumerable:true,configurable:true});
      } else Object.defineProperty(invokeDelayMs,id,{value:deadlineMs+offset,enumerable:true,configurable:true});
      return [id,offset===null?null:deadlineMs+offset];
    }));
    const report=exploreXState(machine,{...options,replayOnActor:true,invokeOutcomes,invokeDelayMs});
    scenarios.push({delays,report});
  }
  const failures=scenarios.filter(s=>s.report.result==='FAILS' && s.report.replays?.trace?.matched);
  const complete=scenarios.length===total && scenarios.every(s=>s.report.result==='EXHAUSTED' && s.report.coverage.exhaustive);
  return {result:failures.length?'FAILS':complete?'EXHAUSTED':'UNKNOWN',
    total,scenarios,violations:failures.length,scope:'sampled-deadline-grid'};
}
module.exports.exploreDeadlineRaces=exploreDeadlineRaces;
