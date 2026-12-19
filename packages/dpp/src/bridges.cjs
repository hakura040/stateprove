'use strict';
// Bidirectional Mermaid stateDiagram-v2 <-> .dpp 1.0 bridge + Vitest/Jest counterexample generator.
const { modelOf, buildDiagramLayout } = require('./dpp-adapter.cjs');

function warnLoss(opts, message) {
  opts.onWarning?.(message);
  if (opts.strict) throw new Error('Conversion loss: ' + message);
}

function dppToMermaid(source, opts = {}) {
  const M = typeof source === 'string' ? modelOf(source, opts) : source;
  const kids = new Map();
  const byName = new Map(M.states.map((s) => [s.name, s]));
  for (const s of M.states) {
    const p = s.parent || '';
    if (!kids.has(p)) kids.set(p, []);
    kids.get(p).push(s);
  }
  // one id per state: A.B and A_B both give A_B by the dots alone, so a later one gets a suffix (before: they were one node, and the
  // transition A.B -> A_B became a self loop)
  const ids = new Map(), used = new Set();
  for (const s of M.states) { const base = s.name.replace(/\./g, '_'); let id = base, k = 2; while (used.has(id)) id = base + '_' + k++; used.add(id); ids.set(s.name, id); }
  const idOf = (name) => ids.get(name) || name.replace(/\./g, '_');
  const lines = ['stateDiagram-v2'];
  const losses = [];
  if (M.states.some(s=>s.invariant || s.entry || s.exit)) losses.push('state behavior');
  if (M.transitions.some(t=>t.guard || t.action)) losses.push('guards/actions');
  if (M.transitions.some(t=>t.kind==='internal' || t.sourceKind!=='state')) losses.push('transition scope');
  if (M.timers?.length || M.values?.length || M.events?.some(e=>e.parameters?.length)) losses.push('data/timers');
  if (losses.length) {
    const message = 'Mermaid is a structural view, omitting ' + losses.join(', ');
    warnLoss(opts, message);
    lines.push('  %% ' + message);
  }

  function emitChildren(parentName, indent) {
    const list = kids.get(parentName) || [];
    const parent = byName.get(parentName);
    const init = parentName === '' ? M.initial : (parent && parent.initialChild);
    if (init) lines.push(`${indent}[*] --> ${idOf(init)}`);
    for (const s of list) {
      const sub = kids.get(s.name) || [];
      const short = s.name.slice(s.name.lastIndexOf('.') + 1);
      if (sub.length) {
        lines.push(`${indent}state "${short}" as ${idOf(s.name)} {`);
        emitChildren(s.name, indent + '  ');
        lines.push(`${indent}}`);
      } else {
        lines.push(`${indent}state "${short}" as ${idOf(s.name)}`);
      }
    }
  }

  emitChildren('', '  ');
  for (const t of M.transitions) {
    if (t.sourceKind === 'global' || t.source === '*') continue;
    const src = idOf(t.source.replace(/\.\*$/, ''));
    const tgt = t.target ? idOf(t.target) : src;
    const trig = typeof t.trigger === 'string' ? t.trigger : (t.triggerKind || 'auto');
    lines.push(`  ${src} --> ${tgt} : ${trig}`);
  }
  return lines.join('\n') + '\n';
}

const DPP_RESERVED = new Set([
  'language', 'model', 'enum', 'input', 'var', 'const', 'event', 'initial', 'state',
  'timer', 'entry', 'exit', 'invariant', 'transition', 'from', 'on', 'external', 'internal',
  'to', 'priority', 'guard', 'action', 'start', 'for', 'cancel', 'auto', 'timeout',
  'interrupt', 'high', 'normal', 'low', 'true', 'false', 'AND', 'OR', 'XOR', 'NOT',
  'bool', 'int', 'real', 'string', 'duration', 'PI',
  'to_real', 'abs', 'min', 'max', 'floor', 'ceil', 'round', 'sqrt', 'pow', 'sin', 'cos', 'tan',
]);

function sanitizeIdent(raw, fallback = 'S', prefix = 's_') {
  const s = String(raw || '').replace(/[^A-Za-z0-9_]/g, '_').replace(/^_+|_+$/g, '');
  if (!s) return fallback;
  const ident = /^[0-9]/.test(s) ? fallback + '_' + s : s;
  return DPP_RESERVED.has(ident) ? prefix + ident : ident;
}

function sanitizeEventLabel(label) {
  const cleaned = String(label || '')
    .replace(/\[[^\]]*\]/g, '') // strip [guard] annotations
    .replace(/\([^)]*\)/g, '')  // strip parenthetical notes
    .trim();
  if (!cleaned || cleaned.toLowerCase() === 'auto') return 'auto';
  return sanitizeIdent(cleaned, 'EV', 'ev_');
}

function mermaidToDpp(mermaidText, opts = {}) {
  const { modelName = 'MermaidModel' } = opts;
  if (/%% Mermaid is a structural view/.test(mermaidText)) warnLoss(opts,'Source diagram omits model semantics');
  const rawLines = String(mermaidText || '').split(/\r?\n/);
  const root = { id: '', path: '', initial: null, children: new Map() };
  const stack = [root];
  const allByShort = new Map();
  const events = new Set();
  const rawTransitions = [];

  function ensureState(container, shortId) {
    const id = sanitizeIdent(shortId);
    if (!container.children.has(id)) {
      const p = container.path ? `${container.path}.${id}` : id;
      const node = { id, path: p, initial: null, children: new Map() };
      container.children.set(id, node);
      if (!allByShort.has(id)) allByShort.set(id, node);
    }
    return container.children.get(id);
  }

  for (const raw of rawLines) {
    const line = raw.trim();
    if (!line || line.startsWith('%%') || /^stateDiagram(-v2)?\b/.test(line) || line.startsWith('note ')) continue;
    if (line === '}') {
      if (stack.length > 1) stack.pop();
      continue;
    }
    const cur = stack[stack.length - 1];

    // Composite state open: `state "Label" as Id {` or `state Id {`
    const mCompAs = /^state\s+"[^"]*"\s+as\s+([A-Za-z0-9_]+)\s*\{$/.exec(line);
    const mComp = !mCompAs && /^state\s+([A-Za-z0-9_]+)\s*\{$/.exec(line);
    if (mCompAs || mComp) {
      const id = sanitizeIdent((mCompAs || mComp)[1]);
      const node = ensureState(cur, id);
      stack.push(node);
      continue;
    }

    // Stereotype / alias state: `state choice_funds <<choice>>` or `state "Label" as Id`
    const mAs = /^state\s+"[^"]*"\s+as\s+([A-Za-z0-9_]+)\s*$/.exec(line);
    const mStereo = !mAs && /^state\s+([A-Za-z0-9_]+)\s*<<[^>]+>>\s*$/.exec(line);
    if (mAs || mStereo) {
      ensureState(cur, (mAs || mStereo)[1]);
      continue;
    }

    // Transition: A --> B : EVENT
    const mTr = /^(\[\*\]|[A-Za-z0-9_]+)\s*-->\s*(\[\*\]|[A-Za-z0-9_]+)(?:\s*:\s*(.+))?$/.exec(line);
    if (mTr) {
      const from = mTr[1], to = mTr[2], label = (mTr[3] || '').trim();
      if (from === '[*]') {
        const node = ensureState(cur, to);
        if (!cur.initial) cur.initial = node.id;
        continue;
      }
      if (to === '[*]') {
        warnLoss(opts,'Mermaid final transition is omitted');
        continue;
      }
      // the ends are resolved after the whole diagram is read: a Mermaid id names one state wherever it is declared (before: an end not
      // yet seen in this composite became a new child of it, so a transition out of a composite went to a copy inside)
      const ev = sanitizeEventLabel(label);
      if (label && ev !== label) warnLoss(opts,'Mermaid event label was simplified to ' + ev);
      if (ev !== 'auto') events.add(ev);
      rawTransitions.push({ cur, fromId: from, toId: to, trigger: ev });
    }
  }

  const resolve = (cur, raw) => allByShort.get(sanitizeIdent(raw)) || ensureState(cur, raw);
  for (const t of rawTransitions) { t.from = resolve(t.cur, t.fromId); t.to = resolve(t.cur, t.toId); }
  if (!root.children.size) ensureState(root, 'Idle');
  if (!root.initial) root.initial = [...root.children.keys()][0];

  const out = [
    'language dpp 1.0;',
    '',
    `model ${sanitizeIdent(modelName, 'MermaidModel')} {`,
    ...[...events].map((e) => `  event ${e};`),
    `  initial ${root.initial};`,
  ];

  function emitState(node, indent) {
    if (!node.children.size) {
      out.push(`${indent}state ${node.id} { }`);
      return;
    }
    const init = node.initial || [...node.children.keys()][0];
    out.push(`${indent}state ${node.id} {`);
    out.push(`${indent}  initial ${init};`);
    for (const child of node.children.values()) emitState(child, indent + '  ');
    out.push(`${indent}}`);
  }
  for (const child of root.children.values()) emitState(child, '  ');

  // only an edge drawn twice (the same ends and event) is dropped; two edges of one event to two states (their [guards] are not
  // converted) are both kept, and prove reports the choice between them (before: the second one was lost without a word)
  const seenPairs = new Set();
  rawTransitions.forEach((t, i) => {
    const key = `${t.from.path}|${t.trigger}|${t.to.path}`;
    if (seenPairs.has(key)) return;
    seenPairs.add(key);
    out.push(`  transition T${i} from ${t.from.path} on ${t.trigger} external to ${t.to.path} priority normal { }`);
  });

  out.push('}', '');
  return out.join('\n');
}

function generateVitestFromReplay({ modelName = 'Model', replay = [], code = 'FAILS', kind = 'dpp' } = {}) {
  const safeName = sanitizeIdent(modelName, 'Model');
  if (kind === 'xstate') {
    if (code !== 'INVARIANT_VIOLATION') throw Error('INVARIANT_COUNTEREXAMPLE_REQUIRED');
    return `import { test } from 'vitest';
import { runActorRegression } from '@stateprove/xstate';
import { machine } from './machine.cjs';
const steps = JSON.parse(${JSON.stringify(JSON.stringify(replay))});
test('Stateprove actor preserves its invariants', () => runActorRegression(machine,{steps}));
`;
  }

  const ops = [];
  for (const st of replay) {
    if (st.op === 'start') ops.push(`    expect(session.start(${JSON.stringify(st.inputs || {})}).ok).toBe(true);`);
    else if (st.op === 'dispatch') {
      if (st.inputs) ops.push(`    expect(session.setInputs(${JSON.stringify(st.inputs)}).ok).toBe(true);`);
      ops.push(`    expect(session.dispatch(${JSON.stringify(st.event)}, ${JSON.stringify(st.args || {})}).ok).toBe(true);`);
    } else if (st.op === 'setInputs') {
      ops.push(`    expect(session.setInputs(${JSON.stringify(st.inputs || {})}).ok).toBe(true);`);
    } else if (st.op === 'advance') {
      ops.push(`    expect(session.advance(${JSON.stringify(st.d)}).ok).toBe(true);`);
    }
  }
  return `import { describe, it, expect } from 'vitest';
import fs from 'node:fs';
import { createV53StepEngineFactory } from '@stateprove/dpp';

describe('${safeName} — Stateprove counterexample regression', () => {
  it('fixes ${code} (${replay.length} steps)', () => {
    const source = fs.readFileSync('${safeName}.dpp', 'utf8');
    const session = createV53StepEngineFactory(source).createSession();
${ops.join('\n')}
  });
});
`;
}

function astToJs(n, varSet, constVals) {
  if (!n) return 'true';
  if (n.kind === 'Literal') {
    if (n.literalType === 'bool') return (n.value === true || n.value === 'true') ? 'true' : 'false';
    if (n.literalType === 'string') return JSON.stringify(String(n.value));
    if (n.literalType === 'duration') return String(durationMicros(n.value));
    return String(n.value);
  }
  if (n.kind === 'NameExpression') {
    const parts = Array.isArray(n.parts) ? n.parts : [n.name];
    const p0 = parts[0];
    if (parts.length === 1) {
      if (varSet.has(p0)) return `context.${p0}`;
      if (constVals && constVals.has(p0)) {
        const cv = constVals.get(p0);
        return typeof cv === 'string' ? JSON.stringify(cv) : String(cv);
      }
      // an argument of the event (before: the bare name, a ReferenceError in the generated module)
      if (varSet.params && varSet.params.has(p0)) return `event.${p0}`;
      return p0;
    }
    return JSON.stringify(parts[parts.length - 1]);
  }
  if (n.kind === 'QualifiedNameExpression') {
    const parts = Array.isArray(n.parts) ? n.parts : [];
    return JSON.stringify(parts[parts.length - 1] || '');
  }
  if (n.kind === 'UnaryExpression') {
    const op = n.operator === 'NOT' ? '!' : n.operator;
    return `(${op}${astToJs(n.operand || n.argument || n.expression, varSet, constVals)})`;
  }
  if (n.kind === 'BinaryExpression') {
    const opMap = { AND: '&&', OR: '||', XOR: '!==', '==': '===', '!=': '!==' };
    const op = opMap[n.operator] || n.operator;
    return `(${astToJs(n.left, varSet, constVals)} ${op} ${astToJs(n.right, varSet, constVals)})`;
  }
  if (n.kind === 'CallExpression') {
    // round of .dpp takes a tie away from zero, as V53 does (before: Math.round, which takes it up: round(-2.5) gave -2, V53 -3)
    if (n.callee === 'round') return `((v) => Math.sign(v) * Math.round(Math.abs(v)))(${(n.args || []).map((a) => astToJs(a, varSet, constVals)).join(', ')})`;
    const fnMap = { min: 'Math.min', max: 'Math.max', abs: 'Math.abs', floor: 'Math.floor', ceil: 'Math.ceil', sqrt: 'Math.sqrt', pow: 'Math.pow', sin: 'Math.sin', cos: 'Math.cos', tan: 'Math.tan' };
    if (n.callee === 'to_real') return `Number(${(n.args || []).map((a) => astToJs(a, varSet, constVals)).join(', ')})`;
    const fn = fnMap[n.callee] || n.callee;
    return `${fn}(${(n.args || []).map((a) => astToJs(a, varSet, constVals)).join(', ')})`;
  }
  if (n.kind === 'ConditionalExpression') {
    return `(${astToJs(n.test, varSet, constVals)} ? ${astToJs(n.consequent, varSet, constVals)} : ${astToJs(n.alternate, varSet, constVals)})`;
  }
  return 'true';
}

// a duration literal of .dpp (10ms, 2s, 500us, 1min) in microseconds, as V53 keeps it
function durationMicros(v) {
  if (typeof v === 'number') return v;
  const m = /^(\d+)(us|ms|s|min)$/.exec(String(v));
  if (!m) return NaN;
  return Number(m[1]) * { us: 1, ms: 1000, s: 1000000, min: 60000000 }[m[2]];
}

// the assignments of a block one after the other, as V53 runs them (x = 1; y = x gives y 1): one assign of a function on a copy of the
// context (before: an assign object, each value from the context before the block)
function blockToAssignJs(blk, varSet, constVals) {
  if (!blk) return null;
  const list = blk.kind === 'Block' ? (blk.statements || []) : [blk];
  const entries = [];
  for (const st of list) {
    if (st.kind === 'AssignmentStatement') {
      const expr = astToJs(st.expression, varSet, constVals);
      entries.push(`context[${JSON.stringify(st.target)}] = ${expr};`);
    }
  }
  return entries.length ? `assign(({ context: c0, event }) => { const context = { ...c0 }; ${entries.join(' ')} return context; })` : null;
}

// Convert .dpp source (or TransitionSystemIR) into XState v5 JavaScript module code.
function dppToXState(sourceOrIR, opts = {}) {
  const M = typeof sourceOrIR === 'string' ? modelOf(sourceOrIR, opts) : sourceOrIR;
  const varSet = new Set(M.values.filter((v) => v.storage === 'var' || v.storage === 'input').map((v) => v.name));
  varSet.params = new Set((M.events || []).flatMap((e) => (e.parameters || []).map((q) => q.name)));
  const byParent = new Map();
  for (const s of M.states) {
    const p = s.parent || '';
    if (!byParent.has(p)) byParent.set(p, []);
    byParent.get(p).push(s);
  }
  const trBySource = new Map();
  // XState takes the first enabled transition in its list, V53 the one of the highest rank (priority, then the deeper source, then a
  // named source over a wildcard; a tie is an error): the list is in rank order, so XState takes the same one whenever V53 takes one
  // (before: the order of the source, and a low transition written first beat a high one)
  const rankCmp = (a, b) => { for (let i = 0; i < 3; i++) { const d = ((b.rank || [])[i] || 0) - ((a.rank || [])[i] || 0); if (d) return d; } return 0; };
  for (const t of [...M.transitions].sort(rankCmp)) {
    if (!trBySource.has(t.source)) trBySource.set(t.source, []);
    trBySource.get(t.source).push(t);
  }
  const constVals = new Map(M.values.filter((v) => v.storage === 'const' && v.initial).map((v) => [v.name, v.initial.value]));
  const timerDurations = new Map();
  // the timers started in an entry, an exit or an action (before: entries only; a timer started elsewhere fired after 1000 ms)
  const blocksOf = (b) => (!b ? [] : b.kind === 'Block' ? (b.statements || []) : [b]);
  const allStarts = [...M.states.flatMap((s) => [...blocksOf(s.entry), ...blocksOf(s.exit)]), ...M.transitions.flatMap((t) => blocksOf(t.action))];
  {
    const stmts = allStarts;
    for (const st of stmts) {
      if (st.kind === 'TimerStartStatement' && st.timer && st.duration) {
        const tn = Array.isArray(st.timer) ? st.timer.join('.') : String(st.timer);
        let rawDur = 1000000;
        if (st.duration.kind === 'Literal') rawDur = durationMicros(st.duration.value);
        else if (st.duration.kind === 'NameExpression') {
          const nm = Array.isArray(st.duration.parts) ? st.duration.parts[0] : st.duration.name;
          if (constVals.has(nm)) rawDur = Number(constVals.get(nm));
        }
        // V53 stores duration constants in microseconds; convert to XState milliseconds.
        // (before: Number('10s') was NaN and became 1000, and 500us was taken as 500 ms)
        if (!Number.isFinite(rawDur)) throw new Error('dppToXState: the duration of timer ' + tn + ' is not a literal or a constant');
        const ms = rawDur / 1000;
        if (timerDurations.has(tn) && timerDurations.get(tn) !== ms) throw new Error('dppToXState: timer ' + tn + ' is started with two durations (XState after takes one)');
        timerDurations.set(tn, ms);
      }
    }
  }

  // an XState after starts on the entry of its state and stops on its exit: a timer started in an exit or an action, or cancelled, has
  // no such form (before: converted without a word, and the timeout came at another time)
  const entryStmts = new Set(M.states.flatMap((s) => blocksOf(s.entry)));
  if (allStarts.some((st) => st.kind === 'TimerCancelStatement' || (st.kind === 'TimerStartStatement' && !entryStmts.has(st)))) {
    warnLoss(opts, 'XState after cannot preserve a timer started outside an entry or cancelled');
  }
  if (M.transitions.some(t=>t.sourceKind !== 'state')) {
    warnLoss(opts, 'XState export cannot preserve all wildcard or descendant transitions');
  }
  function formatTrObj(t) {
    const parts = [];
    if (t.target) parts.push(`target: ${JSON.stringify('#' + M.name + '.' + t.target)}`);
    if (t.kind === 'external' && t.target === t.source) parts.push('reenter: true');
    if (t.guard) parts.push(`guard: ({ context, event }) => ${astToJs(t.guard, varSet, constVals)}`);
    const act = blockToAssignJs(t.action, varSet, constVals);
    if (act) parts.push(`actions: ${act}`);
    return `{ ${parts.join(', ')} }`;
  }

  function emitState(st, indent) {
    const short = st.name.slice(st.name.lastIndexOf('.') + 1);
    const kids = byParent.get(st.name) || [];
    const trs = trBySource.get(st.name) || [];
    const body = [];
    if (!st.leaf && st.initialChild) {
      const initShort = st.initialChild.slice(st.initialChild.lastIndexOf('.') + 1);
      body.push(`${indent}  initial: ${JSON.stringify(initShort)},`);
    }
    const entryAct = blockToAssignJs(st.entry, varSet, constVals);
    if (entryAct) body.push(`${indent}  entry: ${entryAct},`);
    const exitAct = blockToAssignJs(st.exit, varSet, constVals);
    if (exitAct) body.push(`${indent}  exit: ${exitAct},`);
    if (st.invariant) {
      body.push(`${indent}  meta: { invariant: ${JSON.stringify(astToJs(st.invariant, varSet, constVals))} },`);
    }
    const onMap = new Map();
    const alwaysList = [];
    const afterMap = new Map();
    for (const t of trs) {
      if (t.triggerKind === 'auto') {
        alwaysList.push(formatTrObj(t));
      } else if (t.triggerKind === 'timeout') {
        const m = /^timeout\(([^)]+)\)$/.exec(String(t.trigger || ''));
        const tName = m ? m[1] : String(t.trigger || '');
        if (!timerDurations.has(tName)) throw new Error('dppToXState: no start of timer ' + tName + ' was found (its duration is unknown)');
        const ms = timerDurations.get(tName);
        if (!afterMap.has(ms)) afterMap.set(ms, []);
        afterMap.get(ms).push(formatTrObj(t));
      } else {
        const ev = String(t.trigger || 'EVENT');
        if (!onMap.has(ev)) onMap.set(ev, []);
        onMap.get(ev).push(formatTrObj(t));
      }
    }
    if (alwaysList.length) {
      body.push(`${indent}  always: [${alwaysList.join(', ')}],`);
    }
    if (afterMap.size) {
      body.push(`${indent}  after: {`);
      for (const [ms, arr] of afterMap) {
        body.push(`${indent}    ${ms}: ${arr.length === 1 ? arr[0] : `[${arr.join(', ')}]`},`);
      }
      body.push(`${indent}  },`);
    }
    if (onMap.size) {
      body.push(`${indent}  on: {`);
      for (const [ev, arr] of onMap) {
        body.push(`${indent}    ${JSON.stringify(ev)}: ${arr.length === 1 ? arr[0] : `[${arr.join(', ')}]`},`);
      }
      body.push(`${indent}  },`);
    }
    if (kids.length) {
      body.push(`${indent}  states: {`);
      for (const k of kids) body.push(emitState(k, indent + '    '));
      body.push(`${indent}  },`);
    }
    return `${indent}${JSON.stringify(short)}: {\n${body.join('\n')}${body.length ? '\n' : ''}${indent}},`;
  }

  const ctxEntries = [];
  for (const v of M.values) {
    if (v.storage !== 'var' && v.storage !== 'input') continue;
    const raw = v.initial ? v.initial.value : (v.type === 'bool' ? false : v.type === 'string' ? '' : 0);
    const val = (raw && typeof raw === 'object' && raw.member !== undefined) ? raw.member : raw;
    ctxEntries.push(`    ${JSON.stringify(v.name)}: ${JSON.stringify(val)},`);
  }
  const topStates = byParent.get('') || [];
  const initTop = M.initial ? M.initial.slice(M.initial.lastIndexOf('.') + 1) : (topStates[0] ? topStates[0].name : 'Idle');
  const exportName = String(M.name || 'model').replace(/[^A-Za-z0-9_]/g, '_') + 'Machine';
  const lines = [
    `import { createMachine, assign } from 'xstate';`,
    ``,
    `export const ${exportName} = createMachine({`,
    `  id: ${JSON.stringify(M.name)},`,
    `  initial: ${JSON.stringify(initTop)},`,
  ];
  if (ctxEntries.length) {
    lines.push(`  context: {`, ...ctxEntries, `  },`);
  }
  lines.push(`  states: {`);
  for (const s of topStates) lines.push(emitState(s, '    '));
  lines.push(`  },`, `});`, ``);
  return lines.join('\n');
}

function escXml(s) {
  return String(s || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

// Render a standalone SVG statechart diagram for a .dpp 1.0 model.
function dppToSvg(source, opts = {}) {
  const res = buildDiagramLayout(source, opts);
  if (!res || !res.ok || !res.layout) {
    const msg = (res && res.diagnostics && res.diagnostics[0] && res.diagnostics[0].message) || 'Failed to layout .dpp model';
    throw new Error(msg);
  }
  const lay = res.layout;
  const pad = 40;
  const w = Math.max(480, Math.ceil((lay.width || 600) + pad));
  const h = Math.max(280, Math.ceil((lay.height || 320) + pad));
  const out = [
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" width="${w}" height="${h}" style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;background:#0f172a">`,
    `  <defs>`,
    `    <marker id="sp-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">`,
    `      <path d="M 0 1 L 10 5 L 0 9 z" fill="#38bdf8"/>`,
    `    </marker>`,
    `    <marker id="sp-arrow-int" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">`,
    `      <path d="M 0 1 L 10 5 L 0 9 z" fill="#f59e0b"/>`,
    `    </marker>`,
    `  </defs>`,
  ];
  // Parent containers first, then leaf states
  const sortedNodes = [...(lay.nodes || [])].sort((a, b) => (a.depth || 0) - (b.depth || 0));
  for (const n of sortedNodes) {
    const short = n.id.slice(n.id.lastIndexOf('.') + 1);
    if (n.isParent) {
      out.push(`  <g class="sp-node sp-parent" data-id="${escXml(n.id)}">`);
      out.push(`    <rect x="${n.x}" y="${n.y}" width="${n.width}" height="${n.height}" rx="12" fill="#1e293b" fill-opacity="0.55" stroke="#475569" stroke-width="1.5"/>`);
      out.push(`    <text x="${n.x + 12}" y="${n.y + 22}" fill="#94a3b8" font-size="12" font-weight="600">${escXml(short)}</text>`);
      out.push(`  </g>`);
    } else {
      out.push(`  <g class="sp-node sp-leaf" data-id="${escXml(n.id)}">`);
      out.push(`    <rect x="${n.x}" y="${n.y}" width="${n.width}" height="${n.height}" rx="10" fill="#1e293b" stroke="#38bdf8" stroke-width="1.6"/>`);
      out.push(`    <text x="${n.x + n.width / 2}" y="${n.y + n.height / 2 + 4}" text-anchor="middle" fill="#f8fafc" font-size="13" font-weight="600">${escXml(short)}</text>`);
      out.push(`  </g>`);
    }
  }
  // Transitions
  for (const l of (lay.links || [])) {
    if (!l.from || !l.to) continue;
    const isInt = l.priority === 'interrupt';
    const stroke = isInt ? '#f59e0b' : '#38bdf8';
    const marker = isInt ? 'url(#sp-arrow-int)' : 'url(#sp-arrow)';
    const laneOff = ((l.lane || 0) % 5) * 14;
    let d, lx, ly;
    if (l.self || l.from.id === l.to.id) {
      const sx = l.from.x + l.from.width * 0.72;
      const sy = l.from.y;
      const loopH = 26 + laneOff;
      d = `M ${sx} ${sy} C ${sx} ${sy - loopH}, ${sx + 38} ${sy - loopH}, ${sx + 22} ${sy}`;
      lx = sx + 18;
      ly = sy - loopH + 4;
    } else {
      const fx = l.from.x + l.from.width / 2;
      const fy = l.from.y + l.from.height / 2;
      const tx = l.to.x + l.to.width / 2;
      const ty = l.to.y + l.to.height / 2;
      const dx = tx - fx;
      const dy = ty - fy;
      const sx = Math.abs(dx) >= Math.abs(dy) ? (dx >= 0 ? l.from.x + l.from.width : l.from.x) : fx;
      const sy = Math.abs(dx) >= Math.abs(dy) ? fy : (dy >= 0 ? l.from.y + l.from.height : l.from.y);
      const ex = Math.abs(dx) >= Math.abs(dy) ? (dx >= 0 ? l.to.x : l.to.x + l.to.width) : tx;
      const ey = Math.abs(dx) >= Math.abs(dy) ? ty : (dy >= 0 ? l.to.y : l.to.y + l.to.height);
      const bend = (dx >= 0 ? -1 : 1) * (20 + laneOff);
      const mx = (sx + ex) / 2;
      const my = (sy + ey) / 2 + bend;
      d = `M ${sx} ${sy} Q ${mx} ${my} ${ex} ${ey}`;
      lx = mx;
      ly = my - 5;
    }
    const label = String(l.trigger || l.id || '').replace(/^timeout\((?:[^.]+\.)*([^)]+)\)$/, 'after($1)');
    out.push(`  <g class="sp-edge" data-id="${escXml(l.id)}">`);
    out.push(`    <path d="${d}" fill="none" stroke="${stroke}" stroke-width="1.6" marker-end="${marker}"/>`);
    if (label) {
      out.push(`    <text x="${lx.toFixed(1)}" y="${ly.toFixed(1)}" text-anchor="middle" fill="#e2e8f0" font-size="11" paint-order="stroke" stroke="#0f172a" stroke-width="3">${escXml(label)}</text>`);
    }
    out.push(`  </g>`);
  }
  if (opts && opts.verdict) {
    const v = String(opts.verdict);
    const ok = v === 'PROVED' || v === 'PROVED_EXACT_REALS';
    const fill = ok ? '#15803d' : v === 'FAILS' ? '#b91c1c' : '#b45309';
    const label = `Stateprove: ${v}`;
    const bw = Math.max(120, label.length * 7 + 20);
    const bx = w - bw - 12;
    out.push(`  <g class="sp-badge">`);
    out.push(`    <rect x="${bx}" y="10" width="${bw}" height="24" rx="12" fill="${fill}"/>`);
    out.push(`    <text x="${bx + bw / 2}" y="26" text-anchor="middle" fill="#ffffff" font-size="11" font-weight="700">${escXml(label)}</text>`);
    out.push(`  </g>`);
  }
  out.push(`</svg>`);
  return out.join('\n') + '\n';
}

module.exports = { dppToMermaid, mermaidToDpp, dppToXState, dppToSvg, generateVitestFromReplay };
