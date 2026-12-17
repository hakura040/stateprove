'use strict';

// Candidate generation only. Use exact integer arithmetic for backwards
// substitution. The step engine still decides all runtime failures.
const {branches,slot,argumentsFor}=require('./guard-arguments.cjs');
const MAX = BigInt(Number.MAX_SAFE_INTEGER);
const comparisons = new Set(['<','<=','>','>=','==']);

function integer(expr) {
  if (expr?.kind === 'UnaryExpression' && expr.operator === '-') {
    const operand = expr.operand;
    if (operand?.kind !== 'Literal' || operand.literalType !== 'int') return;
    const value = -Number(operand.value);
    if (Number.isSafeInteger(value)) return value;
  }
  if (expr?.kind !== 'Literal' || expr.literalType !== 'int') return;
  const value = Number(expr.value);
  if (Number.isSafeInteger(value)) return value;
}

function name(expr) {
  if (expr?.kind === 'NameExpression' && expr.parts.length === 1) return expr.parts[0];
}

// Expand sign * expr into coefficients and return its constant part.
// Reject nonlinear operations and large expansions instead of approximating.
function expand(expr, sign, terms, scope) {
  const stack = [[expr,sign]];
  let constant = 0n;
  for (let i=0; stack.length; i++) {
    if (i >= 64) return;
    const [node,k] = stack.pop();
    const id = name(node);
    const key = scope.get(id) ?? id;
    if (key !== undefined) {
      const coefficient = (terms.get(key) ?? 0) + k;
      if (Math.abs(coefficient) > 1024) return;
      if (coefficient) terms.set(key,coefficient);
      else terms.delete(key);
    } else if (node?.kind === 'BinaryExpression' && ['+','-'].includes(node.operator)) {
      stack.push([node.left,k],[node.right,node.operator === '+' ? k : -k]);
    } else if (node?.kind === 'BinaryExpression' && node.operator === '*') {
      const left = integer(node.left);
      const factor = left ?? integer(node.right);
      if (factor === undefined || Math.abs(k * factor) > 1024) return;
      if (factor) stack.push([left === undefined ? node.left : node.right, k * factor]);
    } else {
      const value = integer(node);
      if (value === undefined) return;
      constant += BigInt(k) * BigInt(value);
    }
  }
  return constant;
}

// Normalize to sum(coefficient * variable) <= bound. Intersect matching
// constraints and discard impossible opposite bounds before queuing paths.
function constrain(needed, terms, bound) {
  if (!terms.size) return bound >= 0n;
  if (terms.size > 16) return false;
  const sorted = [...terms].sort(([a],[b]) => a < b ? -1 : a > b ? 1 : 0);
  const key = JSON.stringify(sorted);
  const opposite = JSON.stringify(sorted.map(([n,k])=>[n,-k]));
  const limit = sorted.reduce((sum,[,k])=>sum + BigInt(Math.abs(k))*MAX,0n);
  if (bound < -limit || (needed.has(opposite) && needed.get(opposite).bound < -bound)) return false;
  if (!needed.has(key) || needed.get(key).bound > bound) needed.set(key,{terms, bound});
  return needed.size <= 64;
}

function requireGuard(atoms, needed, scope) {
  for (const node of atoms) {
    const op = node.operator;
    if (!comparisons.has(op)) return false;
    const terms = new Map();
    const sign = op === '>' || op === '>=' ? -1 : 1;
    const left = expand(node.left,sign,terms,scope);
    const right = expand(node.right,-sign,terms,scope);
    if (left === undefined || right === undefined) return false;
    const bound = -left-right;
    if (!constrain(needed,terms,bound - (op === '<' || op === '>' ? 1n : 0n))) return false;
    if (op === '==' && !constrain(needed,new Map([...terms].map(([n,k])=>[n,-k])),-bound)) return false;
  }
  return true;
}

function predecessor(edge, needed, scope) {
  let before = new Map(needed);
  const statements = edge.action?.statements ?? [];
  for (let i=statements.length-1; i>=0; i--) {
    const s = statements[i];
    if (s.kind !== 'AssignmentStatement') return;
    if (![...before.values()].some(row => row.terms.has(s.target))) continue;
    const next = new Map();
    for (const row of before.values()) {
      const terms = new Map(row.terms);
      const coefficient = terms.get(s.target);
      let bound = row.bound;
      if (coefficient !== undefined) {
        terms.delete(s.target);
        const offset = expand(s.expression,coefficient,terms,scope);
        if (offset === undefined) return;
        bound -= offset;
      }
      if (!constrain(next,terms,bound)) return;
    }
    before = next;
  }
  return before;
}

function* choices(edge,base,scope) {
  if (!edge.guard) { yield base; return; }
  for (const atoms of branches(edge.guard)) {
    const rows = new Map(base);
    if (requireGuard(atoms,rows,scope)) yield rows;
  }
}

function* guardPaths(model,deadline) {
  const events = new Map(model.events.filter(e=>e.parameters.every(p=>p.type==='int'))
    .map(e=>[e.name,e.parameters]));
  const scopeOf=(edge,step)=>new Map(events.get(edge.trigger).map(p=>[p.name,slot(step,p.name)]));
  const children = new Map(model.states.map(s=>[s.name,s.initialChild]));
  let initial = model.initial;
  for (let i=0; children.get(initial); i++) {
    if (i>=128) return;
    initial = children.get(initial);
  }
  const incoming = new Map();
  const queue = [];
  for (const edge of model.transitions) {
    if (Date.now() >= deadline) return;
    if (edge.triggerKind !== 'event' || !events.has(edge.trigger)) continue;
    const target = edge.kind === 'internal' ? edge.source : edge.target;
    if (!incoming.has(target)) incoming.set(target,[]);
    incoming.get(target).push(edge);
    if (queue.length >= 16 || (!edge.guard && !events.get(edge.trigger).length)) continue;
    for (const needed of choices(edge,new Map(),scopeOf(edge,0))) {
      if (queue.length >= 16) break;
      if (needed.size || events.get(edge.trigger).length)
        queue.push({goal:queue.length,state:edge.source,needed,path:[edge.trigger]});
    }
  }
  // A return to the initial control state need not restore its counters.
  // Continue walking backwards until known initial values fit the bounds.
  const values = new Map(model.values.filter(v=>v.storage === 'var' && v.type === 'int')
    .map(v=>[v.name,v.initial?.value]));
  const seen = new Set();
  let emitted = 0;
  for (const {goal,state,needed,path} of queue) {
    if (Date.now() >= deadline) return;
    if (state === initial) {
      let count=0;
      for (const candidate of argumentsFor(path,events,needed,values,deadline)) {
        yield candidate;
        if (++emitted === 32) return;
        if (++count === 5) break;
      }
      if (count) continue;
    }
    if (path.length >= 128) continue;
    for (const edge of incoming.get(state) ?? []) {
      if (queue.length >= 512 || Date.now() >= deadline) break;
      const scope = scopeOf(edge,path.length);
      // A self-loop that cannot change a required variable cannot enable this suffix.
      if ((edge.kind === "internal" || edge.source === state) && !edge.action?.statements?.some(s =>
        [...needed.values()].some(row => row.terms.has(s.target)))) continue;
      const base = predecessor(edge,needed,scope);
      if (!base) continue;
      for (const before of choices(edge,base,scope)) {
        if (queue.length >= 512) break;
        const key = JSON.stringify([goal,edge.source,[...before].map(([k,row])=>[k,String(row.bound)])]);
        if (seen.has(key)) continue;
        seen.add(key);
        queue.push({goal,state:edge.source,needed:before,path:[edge.trigger,...path]});
      }
    }
  }
}
module.exports = {guardPaths};
