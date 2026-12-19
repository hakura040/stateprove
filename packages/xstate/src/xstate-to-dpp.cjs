'use strict';
// Converts an XState v5 machine/config into valid .dpp 1.0 source code.
const { xstateToIR } = require('./xstate-adapter.cjs');

const DPP_RESERVED = new Set([
  'language', 'model', 'enum', 'input', 'var', 'const', 'event', 'initial', 'state',
  'timer', 'entry', 'exit', 'invariant', 'transition', 'from', 'on', 'external', 'internal',
  'to', 'priority', 'guard', 'action', 'start', 'for', 'cancel', 'auto', 'timeout',
  'interrupt', 'high', 'normal', 'low', 'true', 'false', 'AND', 'OR', 'XOR', 'NOT',
  'bool', 'int', 'real', 'string', 'duration', 'PI',
  'to_real', 'abs', 'min', 'max', 'floor', 'ceil', 'round', 'sqrt', 'pow', 'sin', 'cos', 'tan',
]);
const safeIdent = (n, prefix = 'id_') => {
  const s = String(n || '').replace(/[^A-Za-z0-9_]+/g, '_').replace(/^_+|_+$/g, '') || prefix + '0';
  const id = /^[0-9]/.test(s) ? prefix + s : s;
  return DPP_RESERVED.has(id) ? prefix + id : id;
};
const safeVar = (n) => safeIdent(n, 'v_');
const safePath = (p) => String(p || '').split('.').map((seg) => safeIdent(seg, 's_')).join('.');

function scanAstTypes(n, flags) {
  if (!n || typeof n !== 'object') return;
  if (n.kind === 'Literal' && n.literalType === 'real') flags.hasReal = true;
  if (n.kind === 'BinaryExpression') {
    if (n.operator === '%') flags.hasMod = true;
    scanAstTypes(n.left, flags);
    scanAstTypes(n.right, flags);
  } else if (n.kind === 'UnaryExpression') {
    scanAstTypes(n.operand || n.argument || n.expression, flags);
  } else if (n.kind === 'CallExpression') {
    for (const a of (n.args || [])) scanAstTypes(a, flags);
  } else if (n.kind === 'ConditionalExpression') {
    scanAstTypes(n.test, flags);
    scanAstTypes(n.consequent, flags);
    scanAstTypes(n.alternate, flags);
  } else if (n.kind === 'Block') {
    for (const s of (n.statements || [])) scanAstTypes(s, flags);
  } else if (n.kind === 'AssignmentStatement') {
    scanAstTypes(n.expression, flags);
  }
}

function exprToDpp(n, promoteReal = false) {
  if (!n) return 'true';
  if (n.kind === 'Literal') {
    if (n.literalType === 'bool') return n.value ? 'true' : 'false';
    if (n.literalType === 'real' || (promoteReal && n.literalType === 'int')) {
      return String(n.value).includes('.') ? String(n.value) : String(n.value) + '.0';
    }
    if (n.literalType === 'duration') return `${n.value}ms`;
    if (n.literalType === 'string') return JSON.stringify(String(n.value));
    return String(n.value);
  }
  if (n.kind === 'NameExpression') {
    const parts = Array.isArray(n.parts) ? n.parts : [n.name];
    return parts.length === 1 ? safeVar(parts[0]) : parts.join('.');
  }
  if (n.kind === 'UnaryExpression') {
    const op = n.operator === 'NOT' ? 'NOT ' : n.operator;
    return `(${op}${exprToDpp(n.operand || n.argument || n.expression, promoteReal)})`;
  }
  if (n.kind === 'CallExpression') {
    return `${n.callee}(${(n.args || []).map((a) => exprToDpp(a, promoteReal)).join(', ')})`;
  }
  if (n.kind === 'BinaryExpression') {
    return `(${exprToDpp(n.left, promoteReal)} ${n.operator} ${exprToDpp(n.right, promoteReal)})`;
  }
  if (n.kind === 'ConditionalExpression') {
    const c = exprToDpp(n.test, promoteReal);
    const a = exprToDpp(n.consequent, promoteReal);
    const b = exprToDpp(n.alternate, promoteReal);
    return `((${c} AND ${a}) OR ((NOT ${c}) AND ${b}))`;
  }
  return 'true';
}

function findFirstConditional(node) {
  if (!node || typeof node !== 'object') return null;
  if (node.kind === 'ConditionalExpression') return node;
  if (node.kind === 'UnaryExpression') return findFirstConditional(node.operand || node.argument || node.expression);
  if (node.kind === 'BinaryExpression') return findFirstConditional(node.left) || findFirstConditional(node.right);
  if (node.kind === 'CallExpression') {
    for (const a of (node.args || [])) { const h = findFirstConditional(a); if (h) return h; }
  }
  return null;
}

function replaceAstNode(node, target, replacement) {
  if (!node || typeof node !== 'object') return node;
  if (node === target) return replacement;
  if (node.kind === 'UnaryExpression') {
    return { ...node, operand: replaceAstNode(node.operand || node.argument || node.expression, target, replacement) };
  }
  if (node.kind === 'BinaryExpression') {
    return { ...node, left: replaceAstNode(node.left, target, replacement), right: replaceAstNode(node.right, target, replacement) };
  }
  if (node.kind === 'CallExpression') {
    return { ...node, args: (node.args || []).map((a) => replaceAstNode(a, target, replacement)) };
  }
  if (node.kind === 'ConditionalExpression') {
    return {
      ...node,
      test: replaceAstNode(node.test, target, replacement),
      consequent: replaceAstNode(node.consequent, target, replacement),
      alternate: replaceAstNode(node.alternate, target, replacement),
    };
  }
  return node;
}

// the expression with each name of the map replaced by its expression (the value an earlier assignment of the action gave it)
function substitute(node, map) {
  if (!node || typeof node !== 'object') return node;
  if (node.kind === 'NameExpression') { const p = Array.isArray(node.parts) ? node.parts : [node.name]; return p.length === 1 && map.has(p[0]) ? map.get(p[0]) : node; }
  if (Array.isArray(node)) return node.map((x) => substitute(x, map));
  const out = {};
  for (const [k, v] of Object.entries(node)) out[k] = v && typeof v === 'object' ? substitute(v, map) : v;
  return out;
}
function namesOf(node, out = new Set()) {
  if (!node || typeof node !== 'object') return out;
  if (node.kind === 'NameExpression') { const p = Array.isArray(node.parts) ? node.parts : [node.name]; if (p.length === 1) out.add(p[0]); return out; }
  for (const v of Object.values(node)) if (v && typeof v === 'object') namesOf(v, out);
  return out;
}

// a conditional in an assignment becomes two transitions, its test in their guards. A guard is read before the action, and for an external
// transition before the exits, so the test is the one of the assignment read back through the assignments before it (x = 5; k = x > 3 ? ..
// gives the guard 5 > 3), and a test that reads a value an exit writes is refused (before: the test as written, read before x = 5: k = 2
// where XState gives 1)
function expandConditionalTransitions(t, depth = 0, exitWritten = new Set()) {
  if (depth >= 4 || !t.action || !t.action.statements) return [t];
  const stmts = t.action.statements;
  for (let i = 0; i < stmts.length; i++) {
    const st = stmts[i];
    if (st.kind !== 'AssignmentStatement') continue;
    const cond = findFirstConditional(st.expression);
    if (!cond) continue;
    const before = new Map();
    for (const s of stmts.slice(0, i)) if (s.kind === 'AssignmentStatement') before.set(s.target, substitute(s.expression, before));
    const test = substitute(cond.test, before);
    if (t.target && [...namesOf(test)].some((n) => exitWritten.has(n))) throw new Error('xstateToDpp: the conditional of ' + t.id + ' reads a value an exit action writes (not convertible to a guard)');
    const gTrue = t.guard ? { kind: 'BinaryExpression', operator: 'AND', left: t.guard, right: test } : test;
    const negTest = { kind: 'UnaryExpression', operator: 'NOT', operand: test };
    const gFalse = t.guard ? { kind: 'BinaryExpression', operator: 'AND', left: t.guard, right: negTest } : negTest;
    const stmtsTrue = stmts.map((s, idx) => idx === i ? { ...s, expression: replaceAstNode(s.expression, cond, cond.consequent) } : s);
    const stmtsFalse = stmts.map((s, idx) => idx === i ? { ...s, expression: replaceAstNode(s.expression, cond, cond.alternate) } : s);
    return [
      ...expandConditionalTransitions({ ...t, id: t.id + '_t', guard: gTrue, action: { kind: 'Block', statements: stmtsTrue } }, depth + 1, exitWritten),
      ...expandConditionalTransitions({ ...t, id: t.id + '_f', guard: gFalse, action: { kind: 'Block', statements: stmtsFalse } }, depth + 1, exitWritten),
    ];
  }
  return [t];
}

function blockToDpp(blk, timerPathMap, promoteReal = false) {
  if (!blk) return [];
  const list = blk.kind === 'Block' ? (blk.statements || []) : [blk];
  return list.map((st) => {
    if (st.kind === 'AssignmentStatement') return `${safeVar(st.target)} = ${exprToDpp(st.expression, promoteReal)};`;
    if (st.kind === 'TimerStartStatement') {
      const raw = Array.isArray(st.timer) ? st.timer.join('.') : String(st.timer);
      const tPath = (timerPathMap && timerPathMap.get(raw)) || safePath(raw);
      return `start ${tPath} for ${exprToDpp(st.duration, false)};`;
    }
    if (st.kind === 'TimerCancelStatement') {
      const raw = Array.isArray(st.timer) ? st.timer.join('.') : String(st.timer);
      const tPath = (timerPathMap && timerPathMap.get(raw)) || safePath(raw);
      return `cancel ${tPath};`;
    }
    return '';
  }).filter(Boolean);
}

function xstateToDpp(machineOrConfig, opts = {}) {
  const M = xstateToIR(machineOrConfig, opts);
  if (M.events.some(e=>e.parameters.length)) throw Error('Event parameters cannot be exported to DPP');
  const byParent = new Map();
  for (const s of M.states) {
    const p = s.parent || '';
    if (!byParent.has(p)) byParent.set(p, []);
    byParent.get(p).push(s);
  }

  // Assign collision-free .dpp short names and full paths for every state (handles dots in keys & duplicate sanitized names)
  const stateShortMap = new Map();
  const statePathMap = new Map();
  function assignNames(parentKey, parentDppPath) {
    const kids = byParent.get(parentKey) || [];
    const used = new Set();
    for (const st of kids) {
      const rawShort = parentKey && st.name.startsWith(parentKey + '.')
        ? st.name.slice(parentKey.length + 1)
        : st.name;
      const base = safeIdent(rawShort, 's_');
      let uniq = base, k = 1;
      while (used.has(uniq)) uniq = `${base}_${k++}`;
      used.add(uniq);
      const fullPath = parentDppPath ? `${parentDppPath}.${uniq}` : uniq;
      stateShortMap.set(st.name, uniq);
      statePathMap.set(st.name, fullPath);
      assignNames(st.name, fullPath);
    }
  }
  assignNames('', '');

  const timersByOwner = new Map();
  const timerPathMap = new Map();
  for (const tm of M.timers) {
    const owner = tm.owner || tm.state;
    const rawShort = tm.name.startsWith(owner + '.') ? tm.name.slice(owner.length + 1) : tm.name.slice(tm.name.lastIndexOf('.') + 1);
    const tShort = safeIdent(rawShort, 't_');
    if (!timersByOwner.has(owner)) timersByOwner.set(owner, []);
    timersByOwner.get(owner).push(tShort);
    const ownerPath = statePathMap.get(owner) || safePath(owner);
    timerPathMap.set(tm.name, `${ownerPath}.${tShort}`);
  }

  // In JS/XState all numbers share a single `number` type; if a model mixes int and real
  // (e.g., elapsed: 0 + interval: 0.1), promote int variables/literals to real for strict .dpp 1.0 typing.
  const typeFlags = { hasReal: M.values.some((v) => v.type === 'real'), hasMod: false };
  for (const s of M.states) {
    scanAstTypes(s.entry, typeFlags);
    scanAstTypes(s.exit, typeFlags);
    scanAstTypes(s.invariant, typeFlags);
  }
  for (const t of M.transitions) {
    scanAstTypes(t.guard, typeFlags);
    scanAstTypes(t.action, typeFlags);
  }
  const promoteReal = typeFlags.hasReal && !typeFlags.hasMod;

  const lines = ['language dpp 1.0;', '', `model ${safeIdent(M.name, 'M_')} {`];
  if (opts.abstractEffects) lines.push('  // Abstract XState model only. Effects or transitions may be omitted.');
  for (const v of M.values) {
    const outType = (promoteReal && v.type === 'int') ? 'real' : v.type;
    const init = v.initial
      ? (outType === 'string' ? JSON.stringify(String(v.initial.value)) : outType === 'real' && !String(v.initial.value).includes('.') ? v.initial.value + '.0' : String(v.initial.value))
      : (outType === 'bool' ? 'false' : outType === 'real' ? '0.0' : outType === 'string' ? '""' : '0');
    lines.push(`  ${v.storage} ${safeVar(v.name)}: ${outType} = ${init};`);
  }
  const eventNameMap = new Map();
  const usedEvents = new Set();
  for (const e of M.events) {
    if (eventNameMap.has(e.name)) continue;
    const baseEv = safeIdent(e.name, 'ev_');
    let uniqEv = baseEv, ek = 1;
    while (usedEvents.has(uniqEv)) uniqEv = `${baseEv}_${ek++}`;
    usedEvents.add(uniqEv);
    eventNameMap.set(e.name, uniqEv);
    lines.push(`  event ${uniqEv};`);
  }
  lines.push(`  initial ${stateShortMap.get(M.initial) || safeIdent(M.initial, 's_')};`);

  function emitState(st, indent) {
    const short = stateShortMap.get(st.name) || safeIdent(st.name, 's_');
    const kids = byParent.get(st.name) || [];
    const tms = timersByOwner.get(st.name) || [];
    lines.push(`${indent}state ${short} {`);
    if (st.initialChild) lines.push(`${indent}  initial ${stateShortMap.get(st.initialChild) || safeIdent(st.initialChild, 's_')};`);
    for (const tm of tms) lines.push(`${indent}  timer ${tm};`);
    if (st.invariant) lines.push(`${indent}  invariant ${exprToDpp(st.invariant, promoteReal)};`);
    const en = blockToDpp(st.entry, timerPathMap, promoteReal);
    if (en.length) lines.push(`${indent}  entry { ${en.join(' ')} }`);
    const ex = blockToDpp(st.exit, timerPathMap, promoteReal);
    if (ex.length) lines.push(`${indent}  exit { ${ex.join(' ')} }`);
    for (const k of kids) emitState(k, indent + '  ');
    lines.push(`${indent}}`);
  }

  for (const top of (byParent.get('') || [])) emitState(top, '  ');

  const seenTrIds = new Set();
  const exitWritten = new Set(M.states.flatMap((s) => ((s.exit && s.exit.statements) || []).filter((x) => x.kind === 'AssignmentStatement').map((x) => x.target)));
  for (const rawT of M.transitions) {
    for (const t of expandConditionalTransitions(rawT, 0, exitWritten)) {
      let trig = 'auto';
      if (t.triggerKind === 'event') trig = eventNameMap.get(t.trigger) || safeIdent(t.trigger, 'ev_');
      else if (t.triggerKind === 'timeout') {
        const m = /^timeout\((.+)\)$/.exec(String(t.trigger));
        trig = m ? `timeout(${timerPathMap.get(m[1]) || safePath(m[1])})` : String(t.trigger);
      }
      const body = [];
      if (t.guard) body.push(`guard ${exprToDpp(t.guard, promoteReal)};`);
      const act = blockToDpp(t.action, timerPathMap, promoteReal);
      if (act.length) body.push(`action { ${act.join(' ')} }`);
      // a transition from the descendants of a state (xstate-adapter: a target inside its own state, not re-entered) is from S.*
      const srcPath = t.sourceKind === 'descendants'
        ? (statePathMap.get(t.source.replace(/\.\*$/, '')) || safePath(t.source.replace(/\.\*$/, ''))) + '.*'
        : (statePathMap.get(t.source) || safePath(t.source));
      const tgtPath = t.target ? (statePathMap.get(t.target) || safePath(t.target)) : null;
      const kindStr = t.kind === 'internal' || !tgtPath ? 'internal' : `external to ${tgtPath}`;
      const baseTid = safeIdent(t.id, 'T_');
      let tid = baseTid, k = 1;
      while (seenTrIds.has(tid)) tid = `${baseTid}_${k++}`;
      seenTrIds.add(tid);
      lines.push(`  transition ${tid} from ${srcPath} on ${trig} ${kindStr} priority normal { ${body.join(' ')} }`);
    }
  }
  lines.push('}', '');
  return lines.join('\n');
}

module.exports = { xstateToDpp };
