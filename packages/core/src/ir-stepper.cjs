'use strict';
// Lightweight generic StepEngine / StepEngineFactory executing TransitionSystemIR directly.
// Zero external dependencies; works in both Node.js and browsers.
const { sourceMatches, rcmp } = require('./smt-encoder.cjs');

const SAFE_MAX = 9007199254740991;
const SAFE_MIN = -9007199254740991;

function defaultOfType(type, enums) {
  if (type === 'bool') return false;
  if (type === 'int' || type === 'real' || type === 'duration') return 0;
  if (type === 'string') return '';
  if (enums && enums[type] && enums[type].length) return enums[type][0];
  return 0;
}

function normEnums(enums) {
  if (!enums) return {};
  if (Array.isArray(enums)) return Object.fromEntries(enums.map((e) => [e.name, [...(e.members || [])]]));
  return Object.fromEntries(Object.entries(enums).map(([k, v]) => [k, Array.isArray(v) ? [...v] : [...(v.members || [])]]));
}

class EvalError extends Error {
  constructor(code, message) {
    super(message);
    this.code = code;
  }
}

// whether an expression is of type real (the static types of the model: env.types, env.ptypes of the event parameters)
function isRealExpr(n, env) {
  if (!n) return false; const k = n.kind, R = (x) => isRealExpr(x, env);
  if (k === 'Literal') return n.literalType === 'real';
  if (k === 'NameExpression') { const name = Array.isArray(n.parts) ? n.parts[0] : n.name; const ty = env.params && Object.hasOwn(env.params, name) && env.ptypes && env.ptypes.has(name) ? env.ptypes.get(name) : env.types && env.types.get(name); return ty === 'real'; }
  if (k === 'UnaryExpression') return R(n.operand || n.argument || n.expression);
  if (k === 'BinaryExpression') return ['+', '-', '*', '/', '%'].includes(n.operator) && (R(n.left) || R(n.right));
  if (k === 'ConditionalExpression') return R(n.consequent) || R(n.alternate);
  if (k === 'CallExpression') return ['to_real', 'sqrt', 'pow', 'sin', 'cos', 'tan'].includes(n.callee) || (['abs', 'min', 'max'].includes(n.callee) && (n.args || []).some(R));
  return false;
}

function evalExpr(node, env) {
  if (!node) return true;
  const k = node.kind;
  if (k === 'Literal') {
    if (node.literalType === 'bool') return node.value === true || node.value === 'true';
    if (node.literalType === 'string') return String(node.value);
    // a duration in microseconds, as V53 (before: Number('10ms') was NaN, an EVAL_ERROR)
    // (a number is already in microseconds: the IR of the XState adapter)
    if (node.literalType === 'duration') { if (typeof node.value === 'number' || /^\d+$/.test(String(node.value))) return Number(node.value); const m = /^(\d+)(us|ms|s|min)$/.exec(String(node.value)); if (!m) throw new EvalError('EVAL_ERROR', 'bad duration literal'); return Number(m[1]) * { us: 1, ms: 1000, s: 1000000, min: 60000000 }[m[2]]; }
    const n = Number(node.value);
    if (!Number.isFinite(n)) throw new EvalError('EVAL_ERROR', 'non-finite literal');
    return n;
  }
  if (k === 'NameExpression') {
    const name = Array.isArray(node.parts) ? node.parts[0] : node.name;
    if (Object.hasOwn(env.params, name)) return env.params[name];
    if (Object.hasOwn(env.vars, name)) return env.vars[name];
    if (Object.hasOwn(env.inputs, name)) return env.inputs[name];
    if (Object.hasOwn(env.consts, name)) return env.consts[name];
    throw new EvalError('EVAL_ERROR', 'unknown identifier: ' + name);
  }
  if (k === 'QualifiedNameExpression') {
    return node.parts[node.parts.length - 1];
  }
  if (k === 'UnaryExpression') {
    const v = evalExpr(node.operand || node.argument || node.expression, env);
    if (node.operator === 'NOT' || node.operator === '!' || node.operator === 'not') return !v;
    if (node.operator === '+') return v;
    if (node.operator === '-') {
      const r = -v;
      if (typeof r === 'number' && !Number.isFinite(r)) throw new EvalError('EVAL_ERROR', 'overflow');
      return r;
    }
    throw new EvalError('EVAL_ERROR', 'unsupported unary op: ' + node.operator);
  }
  if (k === 'CallExpression') {
    // the functions of V53 (before: only min and max; abs, floor, .. were EVAL_ERROR)
    const A = (node.args || []).map((x) => evalExpr(x, env)), x = A[0];
    const fin = (r) => { if (!Number.isFinite(r)) throw new EvalError('EVAL_ERROR', 'non-finite result of ' + node.callee); return r; };
    switch (node.callee) {
      case 'min': return Math.min(...A); case 'max': return Math.max(...A); case 'abs': return Math.abs(x); case 'to_real': return x;
      case 'floor': return Math.floor(x); case 'ceil': return Math.ceil(x);
      case 'round': { const t = Math.trunc(x); return Math.abs(x - t) >= 0.5 ? t + Math.sign(x) : t; }
      case 'sqrt': if (x < 0) throw new EvalError('EVAL_DOMAIN', 'sqrt of a negative number'); return Math.sqrt(x);
      case 'pow': return fin(Math.pow(x, A[1])); case 'sin': return fin(Math.sin(x)); case 'cos': return fin(Math.cos(x)); case 'tan': return fin(Math.tan(x));
      default: throw new EvalError('EVAL_ERROR', 'unsupported call: ' + node.callee); }
  }
  if (k === 'ConditionalExpression') {
    return evalExpr(node.test, env) ? evalExpr(node.consequent, env) : evalExpr(node.alternate, env);
  }
  if (k === 'BinaryExpression') {
    const op = node.operator;
    if (op === 'AND' || op === '&&') return Boolean(evalExpr(node.left, env)) && Boolean(evalExpr(node.right, env));
    if (op === 'OR' || op === '||') return Boolean(evalExpr(node.left, env)) || Boolean(evalExpr(node.right, env));
    if (op === 'XOR') return Boolean(evalExpr(node.left, env)) !== Boolean(evalExpr(node.right, env));
    const a = evalExpr(node.left, env), b = evalExpr(node.right, env);
    if (op === '==') return a === b;
    if (op === '!=') return a !== b;
    if (op === '<') return a < b;
    if (op === '<=') return a <= b;
    if (op === '>') return a > b;
    if (op === '>=') return a >= b;
    let r;
    if (op === '+') r = a + b;
    else if (op === '-') r = a - b;
    else if (op === '*') r = a * b;
    else if (op === '/') {
      if (b === 0) throw new EvalError('DIV_BY_ZERO', 'division by zero');
      // the division of reals by the types of the operands (before: env.isReal was never set, and 1.0 / 2.0 was 0)
      r = !isRealExpr(node, env) ? Math.trunc(a / b) : a / b;
    } else if (op === '%') {
      if (b === 0) throw new EvalError('DIV_BY_ZERO', 'modulo by zero');
      r = a % b;
    } else {
      throw new EvalError('EVAL_ERROR', 'unsupported binary op: ' + op);
    }
    if (!Number.isFinite(r)) throw new EvalError('EVAL_ERROR', 'non-finite arithmetic result');
    // every integer node within +-(2^53-1), as V53 (before: (x + 1) - x passed with x = 2^53 - 1)
    if (!isRealExpr(node, env) && !Number.isSafeInteger(r)) throw new EvalError('EVAL_OVERFLOW', 'an integer leaves the safe integers');
    return r;
  }
  throw new EvalError('EVAL_ERROR', 'unsupported expression kind: ' + k);
}

class IRStepEngine {
  constructor(M) {
    this.M = M;
    this.enums = normEnums(M.enums);
    this.statesByName = new Map(M.states.map((s) => [s.name, s]));
    this.varTypes = new Map(M.values.filter((v) => v.storage === 'var').map((v) => [v.name, v.type]));
    this.consts = Object.fromEntries(
      M.values.filter((v) => v.storage === 'const').map((v) => [v.name, v.initial ? v.initial.value : defaultOfType(v.type, this.enums)])
    );
    this.types = new Map(M.values.map((v) => [v.name, v.type]));
    this.ptypes = new Map(); for (const e of (M.events || [])) for (const q of (e.parameters || [])) if (!this.ptypes.has(q.name) || q.type === 'real') this.ptypes.set(q.name, q.type);
    this.limits = (M.limits && M.limits.microsteps) || 64;
    this.leafState = null;
    this.logicalTime = 0;
    this.variables = {};
    this.inputs = {};
    this.timers = {};
    this.started = false;
  }

  _ancestors(stateName) {
    const out = [];
    for (let s = this.statesByName.get(stateName); s; s = s.parent ? this.statesByName.get(s.parent) : null) out.push(s);
    return out; // leaf -> root
  }

  _resolveLeaf(stateName) {
    let cur = this.statesByName.get(stateName);
    while (cur && !cur.leaf && cur.initialChild) {
      cur = this.statesByName.get(cur.initialChild);
    }
    return cur ? cur.name : stateName;
  }

  _execBlock(block, params) {
    if (!block) return;
    const stmts = block.kind === 'Block' ? (block.statements || []) : [block];
    const env = { vars: this.variables, inputs: this.inputs, consts: this.consts, params: params || {}, types: this.types, ptypes: this.ptypes };
    for (const st of stmts) {
      if (st.kind === 'AssignmentStatement') {
        const val = evalExpr(st.expression, env);
        const ty = this.varTypes.get(st.target);
        if ((ty === 'int' || ty === 'duration') && (typeof val !== 'number' || !Number.isSafeInteger(val) || val > SAFE_MAX || val < SAFE_MIN)) {
          throw new EvalError('INTEGER_OVERFLOW', 'safe integer overflow on ' + st.target);
        }
        if (ty === 'duration' && val < 0) throw new EvalError('NEGATIVE_DURATION', 'negative duration on ' + st.target);
        this.variables[st.target] = val;
      } else if (st.kind === 'TimerStartStatement') {
        const d = evalExpr(st.duration, env);
        if (!Number.isSafeInteger(d) || d < 0) throw new EvalError('INVALID_TIMER_DURATION', 'invalid timer duration');
        const tname = Array.isArray(st.timer) ? st.timer.join('.') : st.timer;
        this.timers[tname] = { running: true, deadline: this.logicalTime + d };
      } else if (st.kind === 'TimerCancelStatement') {
        const tname = Array.isArray(st.timer) ? st.timer.join('.') : st.timer;
        this.timers[tname] = { running: false, deadline: 0 };
      }
    }
  }

  _checkInvariants() {
    const env = { vars: this.variables, inputs: this.inputs, consts: this.consts, params: {}, types: this.types, ptypes: this.ptypes };
    for (const st of this._ancestors(this.leafState).reverse()) {
      if (st.invariant && !evalExpr(st.invariant, env)) {
        return { ok: false, code: 'INVARIANT_VIOLATION', message: 'Invariant violated in state ' + st.name };
      }
    }
    return { ok: true };
  }

  _pickTransition(triggerKind, triggerName, params) {
    const env = { vars: this.variables, inputs: this.inputs, consts: this.consts, params: params || {}, types: this.types, ptypes: this.ptypes };
    const candidates = [];
    for (const t of this.M.transitions) {
      if (t.triggerKind !== triggerKind) continue;
      if (triggerKind === 'event' && t.trigger !== triggerName) continue;
      if (triggerKind === 'timeout') {
        const tn = typeof t.trigger === 'string' ? t.trigger : (t.trigger && t.trigger.timer ? 'timeout(' + t.trigger.timer + ')' : '');
        if (tn !== triggerName && tn !== 'timeout(' + triggerName + ')') continue;
      }
      if (!sourceMatches(t, this.leafState)) continue;
      if (t.guard && !evalExpr(t.guard, env)) continue;
      candidates.push(t);
    }
    if (!candidates.length) return { chosen: null, tie: false };
    candidates.sort((a, b) => rcmp(b.rank || [1, 0, 0], a.rank || [1, 0, 0]));
    if (candidates.length > 1 && rcmp(candidates[0].rank || [1, 0, 0], candidates[1].rank || [1, 0, 0]) === 0) {
      return { chosen: null, tie: true };
    }
    return { chosen: candidates[0], tie: false };
  }

  _fire(t, params, fired, trace) {
    fired.push(t.id);
    if (t.kind === 'internal' || !t.target) {
      this._execBlock(t.action, params);
      trace.push({ leafState: this.leafState });
      return;
    }
    // the states exited and entered as V53 executeTransition and the encoder (smt-encoder.cjs): the common prefix of the source (the
    // leaf when the source is not a state) and the target, one shorter when it is the whole source. Before: the LCA of the leaf and
    // the target leaf, so P -> P.B and the self transition of from * did not exit and enter P as V53 does
    const targetLeaf = this._resolveLeaf(t.target);
    const lp = this.leafState.split('.'), sp = t.sourceKind === 'state' ? t.source.split('.') : lp, tp = t.target.split('.');
    let c = 0; while (c < sp.length && c < tp.length && sp[c] === tp[c]) c += 1; if (c === sp.length) c -= 1;
    const bd = Math.max(0, c);
    for (let d = lp.length; d > bd; d -= 1) {
      const name = lp.slice(0, d).join('.'), st = this.statesByName.get(name); if (!st) continue;
      this._execBlock(st.exit, params);
      // the timers of the exited state stop
      for (const tm of (this.M.timers || [])) {
        const tn = tm.name || tm; if ((tm.owner || tm.state) === name || String(tn).startsWith(name + '.')) this.timers[tn] = { running: false, deadline: 0 };
      }
    }
    this._execBlock(t.action, params);
    for (let d = bd + 1; d <= tp.length; d += 1) { const st = this.statesByName.get(tp.slice(0, d).join('.')); if (st) this._execBlock(st.entry, params); }
    for (let st = this.statesByName.get(t.target); st && !st.leaf && st.initialChild;) { st = this.statesByName.get(st.initialChild); if (st) this._execBlock(st.entry, params); }
    this.leafState = targetLeaf;
    trace.push({ leafState: this.leafState });
  }

  _runAuto(fired, trace, steps) {
    while (true) {
      const { chosen, tie } = this._pickTransition('auto', 'auto', {});
      if (tie) return { ok: false, code: 'NONDETERMINISTIC_TRANSITION', message: 'Tie among automatic transitions' };
      if (!chosen) return { ok: true, steps };
      steps += 1;
      if (steps > this.limits) return { ok: false, code: 'MICROSTEP_LIMIT', message: 'Exceeded microstep limit' };
      this._fire(chosen, {}, fired, trace);
    }
  }

  start(initialInputs = {}) {
    this.logicalTime = 0;
    this.variables = {};
    this.inputs = {};
    this.timers = {};
    for (const v of this.M.values) {
      const val = v.initial ? v.initial.value : defaultOfType(v.type, this.enums);
      if (v.storage === 'var') this.variables[v.name] = val;
      else if (v.storage === 'input') this.inputs[v.name] = Object.hasOwn(initialInputs, v.name) ? initialInputs[v.name] : val;
    }
    for (const tm of (this.M.timers || [])) this.timers[tm.name] = { running: false, deadline: 0 };
    const fired = [], trace = [];
    try {
      const leaf = this._resolveLeaf(this.M.initial);
      const anc = this._ancestors(leaf).reverse();
      for (const s of anc) this._execBlock(s.entry, {});
      this.leafState = leaf;
      trace.push({ leafState: leaf });
      const ar = this._runAuto(fired, trace, 0);
      if (!ar.ok) return ar;
      const inv = this._checkInvariants();
      if (!inv.ok) return inv;
      this.started = true;
      return { ok: true, code: 'OK', state: this.leafState, fired, trace };
    } catch (e) {
      return { ok: false, code: e.code || 'EVAL_ERROR', message: e.message };
    }
  }

  setInputs(patch = {}) {
    const snap = this.snapshot();
    const fired = [], trace = [];
    try {
      for (const [k, v] of Object.entries(patch)) if (Object.hasOwn(this.inputs, k)) this.inputs[k] = v;
      const ar = this._runAuto(fired, trace, 0);
      if (!ar.ok) { this.restore(snap); return ar; }
      const inv = this._checkInvariants();
      if (!inv.ok) { this.restore(snap); return inv; }
      return { ok: true, code: 'OK', state: this.leafState, fired, trace };
    } catch (e) {
      this.restore(snap);
      return { ok: false, code: e.code || 'EVAL_ERROR', message: e.message };
    }
  }

  // an operation that fails leaves the state as it was, as V53 (mutate works on a copy); before, the variables, leaf and timers of the
  // failed half of the step stayed
  _save() { return { leaf: this.leafState, time: this.logicalTime, vars: { ...this.variables }, inputs: { ...this.inputs }, timers: Object.fromEntries(Object.entries(this.timers).map(([k, t]) => [k, { ...t }])) }; }
  _undo(b) { this.leafState = b.leaf; this.logicalTime = b.time; this.variables = b.vars; this.inputs = b.inputs; this.timers = b.timers; }
  _atomic(fn) { const b = this._save(); const r = fn(); if (!r.ok) this._undo(b); return r; }

  dispatch(event, args = {}) { return this._atomic(() => this._dispatch(event, args)); }
  advance(duration) { return this._atomic(() => this._advance(duration)); }

  _dispatch(event, args = {}) {
    const fired = [], trace = [];
    try {
      const { chosen, tie } = this._pickTransition('event', event, args);
      if (tie) return { ok: false, code: 'NONDETERMINISTIC_TRANSITION', message: 'Tie on event ' + event };
      if (!chosen) {
        const anyMatching = this.M.transitions.some((t) => t.triggerKind === 'event' && t.trigger === event && sourceMatches(t, this.leafState));
        return { ok: false, rejected: true, code: anyMatching ? 'EVENT_GUARD_REJECTED' : 'EVENT_UNHANDLED', state: this.leafState, fired, trace };
      }
      this._fire(chosen, args, fired, trace);
      const ar = this._runAuto(fired, trace, 1);
      if (!ar.ok) return ar;
      const inv = this._checkInvariants();
      if (!inv.ok) return inv;
      return { ok: true, code: 'OK', state: this.leafState, fired, trace };
    } catch (e) {
      return { ok: false, code: e.code || 'EVAL_ERROR', message: e.message };
    }
  }

  _advance(duration) {
    if (!Number.isSafeInteger(duration) || duration < 0) return { ok: false, rejected: true, code: 'INVALID_DURATION' };
    const target = this.logicalTime + duration;
    if (!Number.isSafeInteger(target)) return { ok: false, code: 'INTEGER_OVERFLOW', message: 'logicalTime overflow' };
    const fired = [], trace = [];
    let steps = 0;
    try {
      while (true) {
        const due = Object.entries(this.timers)
          .filter(([, t]) => t.running && t.deadline <= target)
          .sort((a, b) => (a[1].deadline - b[1].deadline) || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
        if (!due.length) {
          this.logicalTime = target;
          const ar = this._runAuto(fired, trace, steps);
          if (!ar.ok) return ar;
          const inv = this._checkInvariants();
          if (!inv.ok) return inv;
          return { ok: true, code: 'OK', state: this.leafState, fired, trace };
        }
        const [tname, tinfo] = due[0];
        this.logicalTime = tinfo.deadline;
        this.timers[tname] = { running: false, deadline: 0 };
        const { chosen, tie } = this._pickTransition('timeout', tname, {});
        if (tie) return { ok: false, code: 'NONDETERMINISTIC_TRANSITION', message: 'Tie on timeout ' + tname };
        if (!chosen) return { ok: false, code: 'TIMEOUT_UNHANDLED', message: 'Unhandled timeout ' + tname };
        steps += 1;
        if (steps > this.limits) return { ok: false, code: 'MICROSTEP_LIMIT', message: 'Exceeded microstep limit' };
        this._fire(chosen, {}, fired, trace);
        const ar = this._runAuto(fired, trace, steps);
        if (!ar.ok) return ar;
        steps = ar.steps;
      }
    } catch (e) {
      return { ok: false, code: e.code || 'EVAL_ERROR', message: e.message };
    }
  }

  snapshot() {
    const timers = {};
    for (const [k, t] of Object.entries(this.timers)) {
      timers[k] = { running: t.running, remaining: t.running ? t.deadline - this.logicalTime : 0, deadline: t.deadline };
    }
    return {
      leafState: this.leafState,
      state: this.leafState,
      logicalTime: this.logicalTime,
      variables: { ...this.variables },
      values: { ...this.variables },
      inputs: { ...this.inputs },
      timers,
    };
  }

  restore(snap) {
    this.leafState = snap.leafState || snap.state;
    this.logicalTime = snap.logicalTime;
    this.variables = { ...(snap.variables || snap.values) };
    this.inputs = { ...snap.inputs };
    this.timers = {};
    for (const [k, t] of Object.entries(snap.timers || {})) {
      this.timers[k] = { running: !!t.running, deadline: t.running ? (t.deadline !== undefined ? t.deadline : this.logicalTime + t.remaining) : 0 };
    }
  }
}

function createIRStepEngineFactory(M, compilePropertyExpr = null) {
  return {
    createSession() {
      return new IRStepEngine(M);
    },
    ...(compilePropertyExpr ? { compilePropertyExpr } : {}),
  };
}

module.exports = { IRStepEngine, createIRStepEngineFactory, evalExpr };
