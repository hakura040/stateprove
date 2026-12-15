'use strict';

// Instrument only this proof instance. The original certificate check remains
// mandatory. Never cache solver models, cores, or frame-dependent answers.
function search(E, model, deadline, fast) {
  const { IC3lemma, Budget } = require('./ic3ia.cjs');
  const stats = {initHits:0, primeHits:0, pushes:0, generalizations:0, queriesByPhase:{}};
  class Search extends IC3lemma {
    // Integer ranks are arbitrary enumeration IDs, not counters.
    languageCandidates() { return fast ? [] : super.languageCandidates(); }
    affineCandidates() { return fast ? [] : super.affineCandidates(); }
    congruences() { return fast ? [] : super.congruences(); }
    linearCongruences() { return fast ? [] : super.linearCongruences(); }
    houdini(...args) {
      const before = this.queries;
      try { return super.houdini(...args); } finally {
        stats.houdini = (stats.houdini || 0) + this.queries - before;
      }
    }
    prime(l) {
      if (!fast || !this.memo) return super.prime(l);
      if (this.memo.has(l)) { stats.primeHits++; return this.memo.get(l); }
      const p = super.prime(l);
      if (this.memo.size < 8192) this.memo.set(l,p);
      return p;
    }
    generalize(cube,i) {
      stats.generalizations++;
      return super.generalize(cube,i);
    }
    down(cube,i) {
      this.testing = true;
      try { return super.down(cube,i); } finally { this.testing = false; }
    }
    inductive(cube,i) {
      this.testing = true;
      try { return super.inductive(cube,i); } finally { this.testing = false; }
    }
    ask(asm,extra=null) {
      const phase = this.where || 'setup';
      const q = stats.queriesByPhase;
      // down/inductive consume only the verdict for Init & cube.
      const key = fast && this.testing && extra == null && asm[0] === this.aInit &&
        !asm.includes(this.aT) && asm.length <= 65 ? asm.join(',') : null;
      if (key && this.initial.has(key)) {
        this.left(); stats.initHits++; return this.initial.get(key);
      }
      q[phase] = (q[phase] || 0)+1;
      // The push query negates a disjunction. Pass each negated
      // disjunct as an assumption instead of allocating an activation.
      if (fast && phase === 'propagate' && extra != null) {
        const S = this.S, t = S.terms[extra];
        const disj = t.op === 'not' && S.terms[t.args[0]];
        if (disj && disj.op === 'or') {
          stats.pushes++;
          return super.ask([...asm,...disj.args.map(l=>S.mk('not',[l],'Bool'))]);
        }
      }
      const answer = super.ask(asm,extra);
      if (key && this.initial.size < 2048) this.initial.set(key,answer);
      return answer;
    }
    askNotAll(asm,cube) {
      const phase = this.where || 'setup', q = stats.queriesByPhase;
      q[phase] = (q[phase] || 0)+1;
      return super.askNotAll(asm,cube);
    }
  }
  let p;
  const start = Date.now();
  try {
    p = new Search(E,model,{deadline});
    p.memo = new Map();
    p.initial = new Map();
    const result = p.run();
    return {...result,queries:p.queries,ms:Date.now()-start,stats};
  } catch (e) {
    if (!(e instanceof Budget)) throw e;
    return {result:'UNKNOWN',queries:p?.queries || 0,ms:Date.now()-start,stats};
  }
}
module.exports = { search };

// A label connects all its participants, even those with no enabled edge.
// The removed components cannot disable any retained label. Their steps
// stutter on the safety predicate. This does not preserve deadlocks.
function partition(machines,{labels,bad,models}) {
  const keep = new Set(bad.flatMap(pattern=>pattern.map(([i])=>i)));
  const seen = new Set();
  for (const i of keep) for (const event of machines[i].events) {
    if (seen.has(event)) continue;
    seen.add(event);
    for (const j of labels.get(event)) keep.add(j);
  }
  let product = 1, rules = 0;
  for (const i of keep) product = Math.min(Number.MAX_SAFE_INTEGER,product*models[i].states.size);
  for (const event of seen) {
    let size = 1;
    for (const i of labels.get(event)) size = Math.min(Number.MAX_SAFE_INTEGER,size*models[i].edges.get(event).size);
    rules = Math.min(Number.MAX_SAFE_INTEGER,rules+size);
  }
  return {slice:machines.filter((_,i)=>keep.has(i)), product, rules};
}
module.exports.partition = partition;

module.exports.portfolio = symbolic => function proveParallelAuto(machines,options={}) {
  const {validate,proveParallel} = require('./parallel-proof.cjs');
  const input = validate(machines,options);
  const attempts = [];
  function attempt(method,run,reason) {
    const r = run();
    attempts.push({method,reason,result:r.result,code:r.code});
    return {...r,attempts};
  }
  const finite = reason => attempt('finite',()=>proveParallel(machines,{
    ...options, strategy:options.symmetry !== undefined || options.por || !input.decompose ? options.strategy : options.strategy ?? 'auto'
  }),reason);
  if (options.symmetry !== undefined || input.checkDeadlock || options.shared !== undefined || options.rotation !== undefined ||
      options.por !== undefined || !input.decompose || options.strategy !== undefined) return finite('finite-options');
  const {product,rules} = partition(machines,input);
  const {maxRules=4096,timeoutMs=5000} = options;
  if (![maxRules,timeoutMs].every(n=>Number.isSafeInteger(n)&&n>0)) throw new TypeError('Invalid symbolic limits');
  if (!rules || rules>maxRules) return finite('rule-budget');
  const ic3 = reason => attempt('ic3',()=>symbolic(machines,{...options,optimized:true}),reason);
  const large = product>input.maxStates && rules<=128;
  const first = large ? ic3('product-budget') : finite('finite-first');
  if (first.result!=='UNKNOWN' || first.code==='IC3_DISAGREEMENT') return first;
  return large ? finite('symbolic-inconclusive') : ic3('finite-inconclusive');
};
