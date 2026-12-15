'use strict';

// OP-31. Check a generator, not every power. Labels may be renamed:
// equality of the multisets of complete rule tables gives a bijection
// on events, including labels with permanently blocked participants.
function orbitKey(blocks, ids, models, first, actions, bad, verifyOnly=false) {
  if (blocks === undefined) return JSON.stringify;
  const invalid = () => { throw Object.assign(new TypeError('Invalid rotation or asymmetric initial states, rules or property'), { code:'ASYMMETRIC' }); };
  if (!Array.isArray(blocks) || !blocks.length) invalid();
  const period = blocks[0]?.length;
  const used = new Set();
  const permutation = first.map((_, i) => i);
  for (const block of blocks) {
    if (!Array.isArray(block) || (!verifyOnly && block.length !== period) || block.length < 2) invalid();
    for (const [j, id] of block.entries()) {
      const i = ids.get(id), to = ids.get(block[(j + 1) % block.length]);
      if (i === undefined || to === undefined || used.has(i) || first[i] !== first[to]) invalid();
      const states = models[to].states;
      if (models[i].states.size !== states.size) invalid();
      for (const s of models[i].states) if (!states.has(s)) invalid();
      used.add(i);
      permutation[i] = to;
    }
  }
  const table = actions.map(({ rules }) => rules.map(([i, edge]) =>
    [i, Array.from(edge, pair => JSON.stringify(pair)).sort()]));
  function signature(rows, perm) {
    return JSON.stringify(rows.map(row => JSON.stringify(row.map(([i, x]) =>
      [perm[i], x]).sort((a, b) => a[0] - b[0]))).sort());
  }
  const identity = first.map((_, i) => i);
  for (const rows of [bad, table]) {
    if (signature(rows, identity) !== signature(rows, permutation)) invalid();
  }
  if (verifyOnly) return;
  // Only the visited key is canonical. The queue keeps the original
  // orientation so every predecessor edge is a real, executable event.
  // Read rotated coordinates in a fixed order. With safe integer
  // mixed-radix ranks there is no rounding and no hash collision.
  const digits = models.map(m => new Map([...m.states].sort().map((s, i) => [s, i])));
  const bases = digits.map(d => d.size);
  const numeric = Number.isSafeInteger(bases.reduce((n, b) => n * b, 1));
  // Avoid materializing a quadratic permutation table on long rings.
  if (!numeric || period > 64) return value => {
    let best = JSON.stringify(value);
    for (let n = 1; n < period; n++) {
      value = permutation.map(i => value[i]);
      const key = JSON.stringify(value);
      if (key < best) best = key;
    }
    return best;
  };
  const orders = [identity];
  for (let n = 1; n < period; n++) orders.push(permutation.map(i => orders[n-1][i]));
  return value => {
    const code = value.map((s, i) => digits[i].get(s));
    let best = Infinity;
    for (const order of orders) {
      let rank = 0;
      for (let i = 0; i < order.length; i++) rank = rank * bases[i] + code[order[i]];
      if (rank < best) best = rank;
    }
    return best;
  };
}

function preparePor(actions, bad, size) {
  const observed = Array.from({ length: size }, () => new Set());
  for (const pattern of bad) for (const [i, s] of pattern) observed[i].add(s);
  const users = observed.map(() => []);
  for (const action of actions) for (const [i] of action.rules) users[i].push(action);
  for (const action of actions) {
    const members = new Set(action.rules.map(([i]) => i));
    const conflicts = new Set();
    for (const i of members) for (const other of users[i]) if (other !== action) conflicts.add(other);
    // Every conflicting event must be disabled by a participant that
    // cannot move independently. Thus no independent prefix can enable it.
    action.blockers = Array.from(conflicts, other => other.rules.filter(([i]) => members.has(i)));
  }
  return (action, value) => action.rules.every(([i, edge]) =>
    value[i] === edge.get(value[i]) || (!observed[i].has(value[i]) && !observed[i].has(edge.get(value[i]))))
    && action.blockers.every(rules => rules.some(([i, edge]) => !edge.has(value[i])));
}

// Static eligibility is a cost heuristic only. Actual pruning still
// requires the invisibility, dependency and fresh-successor tests.
function plan(actions, domains, deadlock, rotation, por) {
  const size = domains.length;
  const local = actions.some(a => a.rules.length === 1);
  if (!rotation && !deadlock && size > 1 && local) {
    return { method: 'boundary', reason: 'private-steps' };
  }
  // Bound the setup cost for dense alphabets. A common participant
  // precludes independence. Prefer a plain product when none is found.
  const base = rotation ? 'rotation' : 'product';
  if (por === false || size < 2) return { method: base, reason: por === false ? 'por-disabled' : 'singleton' };
  if (actions.length > 256) return { method: base, reason: 'large-alphabet' };
  const participants = actions.map(a => new Set(a.rules.map(([i]) => i)));
  // An always-enabled competitor on a shared coordinate can never
  // satisfy the blocker test. Avoid building POR tables in that case.
  const total = actions.filter(a => a.rules.every(([i, e]) => e.size === domains[i]));
  const eligible = actions.map((a, k) => !total.some(b => b !== a &&
    b.rules.some(([i]) => participants[k].has(i))));
  if (!eligible.some(Boolean)) return { method: base, reason: 'persistent-conflicts' };
  for (let k = 0; k < participants.length; k++) {
    for (let j = 0; j < k; j++) {
      if (!eligible[k] && !eligible[j]) continue;
      if (participants[k].size + participants[j].size > size) continue;
      if (actions[k].rules.every(([i]) => !participants[j].has(i))) {
        return { method: rotation ? 'rotation+por' : 'por', reason: 'disjoint-events' };
      }
    }
  }
  return { method: base, reason: 'dependent-events' };
}

function successor(action, node) {
  const value = node.value.slice();
  for (const [i, edge] of action.rules) value[i] = edge.get(value[i]);
  return { value, prev: node, event: action.event };
}

// Return the full enabled set unless a singleton ample set is safe.
// Every reduced edge discovers a new key, so no cycle is entirely reduced.
function select(actions, node, ample, seen, keyOf, stats) {
  const enabled = actions.filter(a => a.rules.every(([i, edge]) => edge.has(node.value[i])));
  if (ample && enabled.length > 1) for (const action of enabled) {
    if (ample(action, node.value) && !seen.has(keyOf(successor(action, node).value))) {
      stats.reducedExpansions++;
      return [action];
    }
  }
  return enabled;
}

// Strong stubborn sets. An enabled member requires all its conflicts.
// For a disabled member, choose a missing participant and add every
// possible mover of that participant (a necessary enabling set).
function stubborn(actions,bad,size) {
  const observed = Array.from({length:size},()=>new Set());
  for (const row of bad) for (const [i,s] of row) observed[i].add(s);
  const users = observed.map(()=>[]);
  for (const a of actions) for (const [i] of a.rules) users[i].push(a);
  return (node,enabled,seen,keyOf,stats)=>{
    if (enabled.length<2) return enabled;
    for (const seed of enabled.slice(0,8)) {
      const closure=new Set([seed]), selected=[];
      let valid=true;
      for (const a of closure) {
        const missing=a.rules.find(([i,e])=>!e.has(node.value[i]));
        if (missing) {
          for (const b of users[missing[0]]) closure.add(b);
          continue;
        }
        if (a.rules.some(([i,e])=>{
          const s=node.value[i], t=e.get(s);
          return s!==t && (observed[i].has(s)||observed[i].has(t));
        }) || seen.has(keyOf(successor(a,node).value))) { valid=false; break; }
        selected.push(a);
        for (const [i] of a.rules) for (const b of users[i]) closure.add(b);
      }
      if (valid && selected.length<enabled.length) {
        stats.reducedExpansions++;
        return selected;
      }
    }
    return enabled;
  };
}

// Dynamic POR for finite safety using sleep sets. A previously explored
// sibling sleeps only through disjoint steps. A state encountered with
// fewer sleeping actions must be revisited. Intersecting sleep sets can
// only add work. Enabledness for deadlock is evaluated before sleeping.
function independent(a,b) {
  return a.rules.every(([i])=>b.rules.every(([j])=>i!==j));
}

// Each generator is checked independently against the full transition
// system and observation. The group they generate preserves both too.
function symmetryKey(spec,ids,models,first,actions,bad) {
  const check = blocks=>orbitKey(blocks,ids,models,first,actions,bad,true);
  if (Array.isArray(spec)) {
    // Full symmetric groups on disjoint blocks. Adjacent swaps generate
    // every permutation, so sorting yields the orbit minimum directly.
    const used=new Set();
    if (!spec.length) throw new TypeError('Expected symmetry blocks');
    const groups=Array.from(spec,block=>{
      if (!Array.isArray(block) || block.length<2) throw new TypeError('Expected symmetry block');
      return Array.from(block,(id,k)=>{
        if (used.has(id) || !ids.has(id)) throw new TypeError('Invalid symmetry member');
        used.add(id);
        if (k) check([[block[k-1],id]]);
        return ids.get(id);
      });
    });
    return value=>{
      const key=value.slice();
      for (const g of groups) {
        const sorted=g.map(i=>value[i]).sort();
        g.forEach((i,j)=>{key[i]=sorted[j];});
      }
      return JSON.stringify(key);
    };
  }
  const {generators,maxOrbit=4096}=spec ?? {};
  if (!Array.isArray(generators) || !generators.length || !Number.isSafeInteger(maxOrbit) || maxOrbit<1) {
    throw new TypeError('Expected symmetry generators and positive orbit bound');
  }
  const perms=Array.from(generators,blocks=>{
    if (!Array.isArray(blocks)) throw new TypeError('Expected permutation cycles');
    check(blocks);
    const perm=first.map((_,i)=>i);
    for (const block of blocks) block.forEach((id,j)=>{perm[ids.get(id)]=ids.get(block[(j+1)%block.length]);});
    return perm;
  });
  return value=>{
    const original=JSON.stringify(value);
    let best=original;
    const queue=[value], seen=new Set([best]);
    for (const v of queue) for (const perm of perms) {
      const next=perm.map(i=>v[i]), key=JSON.stringify(next);
      if (seen.has(key)) continue;
      // A partial orbit minimum is not canonical. Retain the exact key.
      if (seen.size>=maxOrbit) return original;
      seen.add(key);
      queue.push(next);
      if (key<best) best=key;
    }
    return best;
  };
}

function reducedProduct(machines, models, labels, ids, bad, options) {
  const first = machines.map(m => m.initial);
  const actions = Array.from(labels, ([event, users]) =>
    ({ event, rules: users.map(i => [i, models[i].edges.get(event)]) }));
  const keyOf = options.symmetry === undefined ? orbitKey(options.rotation, ids, models, first, actions, bad)
    : symmetryKey(options.symmetry,ids,models,first,actions,bad);
  const choice = options.auto && plan(actions, models.map(m => m.states.size), options.checkDeadlock, true, options.por);
  const usePor = choice ? choice.method === 'rotation+por' : options.por;
  const dynamic = options.por === 'dpor';
  const choose = options.por === 'stubborn' && stubborn(actions,bad,models.length);
  const ample = usePor && !choose && !dynamic && preparePor(actions, bad, models.length);
  const sleeping = dynamic && new Map([[keyOf(first),new Set()]]);
  const queue = [{ value: first }];
  const seen = new Set([keyOf(first)]);
  const localStates = models.reduce((n, m) => n + m.states.size, 0);
  let transitions = 0;
  const stats = { reducedExpansions: 0 };
  function answer(result, code, node, index) {
    const r = { result, code, states: seen.size, transitions, ...stats,
      groups: 1, retained: models.length, localStates, classes: localStates };
    if (choice) r.plan = [{ ...choice, members: machines.map(m => m.id) }];
    if (node) {
      const path = [];
      for (; node.prev; node = node.prev) path.push(node.event);
      r.trace = path.reverse();
      r.index = index;
    }
    return r;
  }
  for (const node of queue) {
    const { value } = node;
    const hit = bad.findIndex(pattern => pattern.every(([i, s]) => value[i] === s));
    if (hit >= 0) return answer('FAILS', 'FORBIDDEN', node, hit);
    const enabled = select(actions, node, ample, seen, keyOf, stats);
    const selected = choose ? choose(node,enabled,seen,keyOf,stats) : enabled;
    const sleep = dynamic && new Set(node.sleep);
    if (dynamic && selected.some(a=>sleep.has(a))) stats.reducedExpansions++;
    if (!selected.length && options.checkDeadlock) return answer('FAILS', 'DEADLOCK', node, -1);
    for (const action of selected) {
      if (dynamic && sleep.has(action)) continue;
      transitions++;
      const next = successor(action, node);
      const key = keyOf(next.value);
      if (dynamic) {
        const previous = sleeping.get(key);
        next.sleep = new Set([...sleep].filter(b=>independent(b,action) && (!previous || previous.has(b))));
        sleep.add(action);
        if (previous && previous.size===next.sleep.size) continue;
        sleeping.set(key,next.sleep);
      } else if (seen.has(key)) continue;
      if (!seen.has(key) && seen.size >= options.maxStates) return answer('UNKNOWN', 'STATE_LIMIT');
      seen.add(key);
      queue.push(next);
    }
  }
  return answer('PROVED', 'SAFE');
}
// Candidate generation is heuristic. Only the full generator check in
// orbitKey may authorize quotienting. Block order follows the input.
function discover(machines, models, labels, ids, bad) {
  const buckets = new Map();
  for (const [i, m] of models.entries()) {
    const shape = JSON.stringify([machines[i].initial, [...m.states].sort(),
      Array.from(m.edges, ([label, edge]) => JSON.stringify([labels.get(label).length,
        Array.from(edge, pair => JSON.stringify(pair)).sort()])).sort()]);
    if (!buckets.has(shape)) buckets.set(shape, []);
    buckets.get(shape).push(machines[i].id);
  }
  const actions = Array.from(labels, ([event, users]) =>
    ({ event, rules: users.map(i => [i, models[i].edges.get(event)]) }));
  const first = machines.map(m => m.initial);
  const groups = [...buckets.values()].filter(g => g.length > 1).sort((a,b) => b.length-a.length);
  const tried = new Set();
  function valid(blocks) {
    const key = JSON.stringify(blocks);
    if (tried.has(key) || tried.size >= 32) return false;
    tried.add(key);
    try { orbitKey(blocks, ids, models, first, actions, bad); return true; }
    catch (e) { if (e.code !== 'ASYMMETRIC') throw e; return false; }
  }
  for (const g of groups) {
    if (tried.size >= 32) break;
    const same = groups.filter(h => h.length === g.length);
    if (valid(same)) return same;
    if (valid([g])) return [g];
    for (let count = 2; count <= Math.min(8, g.length / 2); count++) {
      if (g.length % count) continue;
      const width = g.length / count;
      const blocks = Array.from({ length: count }, (_, j) => g.slice(j*width, (j+1)*width));
      if (valid(blocks)) return blocks;
    }
  }
  return null;
}

module.exports = { discover, reducedProduct, plan, preparePor, select, successor };
