'use strict';
// Stateprove adapter policy. Keep the shared portfolio and its validation intact.
const { portfolio } = require('./parallel-search.cjs');
const { validate } = require('./parallel-proof.cjs');

// A full permutation block with n members and k states has at most
// C(n+k-1,k-1) multisets. This estimate only chooses a trial. The shared
// kernel must verify every adjacent swap, including the forbidden patterns.
function trySymmetry(auto, machines, options, input) {
  const {models, labels, bad, maxStates} = input;
  const n = models.length, k = models[0].states.size;
  if (n < 4 || n > 32 || k < 2 || k > 8 || models.some(m => m.states.size !== k) ||
      labels.size > 512 || bad.length > 64 || machines.reduce((s,m)=>s+m.transitions.length,0) > 1024) return;
  let estimate = 1;
  for (let i = 1; i < k; i++) estimate = estimate * (n+i) / i;
  if (estimate > Math.min(maxStates,4096)) return;
  // Keep the existing fast path for independent machines and global barriers.
  if (![...labels.values()].some(users => users.length > 1 && users.length < n)) return;
  try {
    const result = auto(machines, {...options, symmetry:[machines.map(m=>m.id)]});
    if (result.result === 'UNKNOWN') return;
    result.attempts[0].reason = 'checked-permutation';
    return result;
  } catch (e) {
    if (e.code !== 'ASYMMETRIC') throw e;
  }
}

module.exports = symbolic => {
  const auto = portfolio(symbolic);
  return function proveParallelAuto(machines, options = {}) {
    const { maxStates = 100000, maxRules = 4096, timeoutMs = 5000 } = options;
    if (options.strategy !== undefined || options.symmetry !== undefined ||
        options.rotation !== undefined || options.por !== undefined ||
        options.shared !== undefined || options.decompose === false ||
        ![maxRules, timeoutMs].every(n => Number.isSafeInteger(n) && n > 0)) {
      return auto(machines, options);
    }
    // Avoid building a second validated graph for small products. The
    // portfolio still validates the original input, including malformed data.
    if (Array.isArray(machines) && machines.every(m => Array.isArray(m?.states)) &&
        machines.reduce((size,m) => size * m.states.length, 1) <= maxStates) {
      return auto(machines, options);
    }
    // With private labels, the finite engine can combine independent
    // reachability sets without enumerating their Cartesian product.
    const input = validate(machines, options);
    const { models, labels } = input;
    const symmetric = trySymmetry(auto, machines, options, input);
    if (symmetric) return symmetric;
    if (input.checkDeadlock) return auto(machines,options);
    const sum = models.reduce((n,m) => n + m.states.size, 0);
    if (sum > maxStates || models.reduce((n,m) => n * m.states.size, 1) <= maxStates) {
      return auto(machines, options);
    }
    if ([...labels.values()].every(users => users.length === 1)) {
      return auto(machines, { ...options, strategy: 'auto' });
    }
    // A single edge per participant fixes the local tuple after each
    // barrier. Identical cohorts have at most one such tuple per label.
    // Overlapping cohorts can retain history: bound the speculative probe.
    const shared = [...labels].filter(([, users]) => users.length > 1);
    if (shared.length <= 16 && labels.size > shared.length &&
        shared.every(([label,users]) => users.every(i=>models[i].edges.get(label).size===1))) {
      const cohorts = new Set(shared.map(([,users])=>users.join(',')));
      const limit = cohorts.size===1 ? maxStates : Math.min(64,maxStates);
      const first = auto(machines, { ...options, maxStates:limit, strategy:'auto' });
      first.attempts[0].reason = cohorts.size===1 ? 'barrier-cohort' : 'overlapping-barriers';
      if (first.result!=='UNKNOWN') return first;
      const fallback=auto(machines, options);
      return {...fallback,attempts:[...first.attempts,...fallback.attempts]};
    }
    return auto(machines, options);
  };
};
