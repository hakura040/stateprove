'use strict';
// @stateprove/dpp — DPP parser, compiler, and TransitionSystemIR adapter (NO proprietary codegen).
const V53 = require('./v53-engine.cjs');
const { Unsupported } = require('@stateprove/core');

const PRI = V53.PRIORITY || { interrupt: 3, high: 2, normal: 1, low: 0 };

function compileDpp(source, opts = {}) {
  const src = String(source);
  const file = opts.file || 'model.dpp';
  try {
    const c = V53.compileSource(src, { file });
    if (!c.ok) {
      return { ok: false, compilation: null, diagnostics: c.diagnostics || [] };
    }
    return { ok: true, compilation: c, diagnostics: c.diagnostics || [] };
  } catch (e) {
    if (e && e.diagnostic) {
      return { ok: false, compilation: null, diagnostics: [e.diagnostic] };
    }
    throw e;
  }
}

function sourceKindOf(src) {
  if (!src) return 'global';
  if (src.kind === 'GlobalWildcardSource') return 'global';
  if (src.kind === 'DescendantWildcardSource') return 'descendants';
  return 'state';
}

function sourceNameOf(src) {
  if (!src) return '*';
  if (src.kind === 'GlobalWildcardSource') return '*';
  if (src.kind === 'DescendantWildcardSource') return src.path.join('.') + '.*';
  return src.path.join('.');
}

function triggerKindOf(tr) {
  if (tr.kind === 'AutoTrigger') return 'auto';
  if (tr.kind === 'TimeoutTrigger') return 'timeout';
  return 'event';
}

function triggerNameOf(tr) {
  if (tr.kind === 'AutoTrigger') return 'auto';
  if (tr.kind === 'TimeoutTrigger') return 'timeout(' + tr.timer.join('.') + ')';
  return tr.event;
}

function modelOf(source, opts = {}) {
  const r = compileDpp(source, opts);
  if (!r.ok) {
    const msg = (r.diagnostics || []).map((d) => (d.code || 'ERR') + ': ' + (d.message || '')).join(' | ');
    const err = new Error('MODEL_INVALID: ' + msg);
    err.code = 'MODEL_INVALID';
    err.diagnostics = r.diagnostics;
    throw err;
  }
  const IR = r.compilation.ir;
  const kids = new Map();
  for (const s of IR.states) {
    if (s.parent != null) {
      if (!kids.has(s.parent)) kids.set(s.parent, []);
      kids.get(s.parent).push(s.name);
    }
  }
  const mem = (s) => (s.declaration && s.declaration.members) || [];
  return {
    name: IR.modelName,
    initial: IR.modelInitial,
    enums: IR.enums.map((e) => ({ name: e.name, members: [...e.members] })),
    values: IR.values.map((v) => ({
      name: v.name,
      storage: v.storage,
      type: v.type,
      initial: v.initial ? { type: v.initial.type, value: v.initial.value } : null,
    })),
    events: IR.events.map((e) => ({
      name: e.name,
      parameters: (e.parameters || []).map((p) => ({ name: p.name, type: p.type })),
    })),
    timers: (IR.timers || []).map((t) => ({ name: t.name, owner: t.owner, state: t.owner })),
    limits: IR.limits,
    states: IR.states.map((s) => ({
      name: s.name,
      parent: s.parent,
      leaf: !kids.has(s.name),
      initialChild: s.initial ? s.name + '.' + s.initial : null,
      entry: (mem(s).find((q) => q.kind === 'Lifecycle' && q.lifecycle === 'entry') || {}).body || null,
      exit: (mem(s).find((q) => q.kind === 'Lifecycle' && q.lifecycle === 'exit') || {}).body || null,
      invariant: (mem(s).find((q) => q.kind === 'Invariant') || {}).expression || null,
    })),
    transitions: IR.transitions.map((t) => {
      const d = t.declaration;
      const sk = sourceKindOf(d.source);
      const sn = sourceNameOf(d.source);
      const tk = triggerKindOf(d.trigger);
      const tn = triggerNameOf(d.trigger);
      const pri = PRI[d.priority] !== undefined ? PRI[d.priority] : 1;
      const depth = sk === 'state' || sk === 'descendants' ? (d.source.path ? d.source.path.length : 0) : 0;
      const exact = sk === 'state' ? 1 : 0; // V53 ranks an explicit parent above its wildcard.
      return {
        id: t.name,
        source: sn,
        sourceKind: sk,
        trigger: tn,
        triggerKind: tk,
        kind: d.transitionKind || 'external',
        target: d.target ? d.target.join('.') : null,
        rank: [pri, depth, exact],
        guard: d.guard || null,
        action: d.action || null,
      };
    }),
  };
}

// the last } of the code: not one in a comment or a string (before: lastIndexOf('}'), and a comment // } after the model put the probe
// declarations outside the model)
function lastCodeBrace(src) {
  let last = -1;
  for (let i = 0; i < src.length; i++) {
    const c = src[i];
    if (c === '/' && src[i + 1] === '/') { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (c === '/' && src[i + 1] === '*') { const e = src.indexOf('*/', i + 2); if (e < 0) break; i = e + 1; continue; }
    if (c === '"') { i++; while (i < src.length && src[i] !== '"') i += src[i] === '\\' ? 2 : 1; continue; }
    if (c === '}') last = i;
  }
  return last;
}

function propertyAst(source, text, beforeAfter = false) {
  const src = String(source);
  const end = lastCodeBrace(src);
  if (end < 0) throw new Unsupported('the model text');
  const M0 = modelOf(src);
  const top = M0.states.find((x) => x.parent == null);
  const ins = [], before = [];
  if (beforeAfter) {
    text = text.replace(/\b(before|after)\.([A-Za-z_][A-Za-z0-9_]*)/g, (_, w, x) => {
      const v = M0.values.find((y) => y.name === x && y.storage !== 'const');
      if (!v) throw new Unsupported('the value ' + w + '.' + x);
      if (w === 'after') return x;
      if (!before.includes(x)) before.push(x);
      return 'SMLB_' + x;
    });
  } else if (/\b(before|after)\./.test(text)) {
    throw new Unsupported('before. and after. are read only in require.expression');
  }
  const t2 = text.replace(/inState\(\s*'([^']*)'\s*\)/g, (_, st) => {
    if (!M0.states.some((x) => x.name === st)) throw new Unsupported('inState of a state that is not in the model: ' + st);
    const n = 'SMLIN' + ins.length;
    ins.push([n, st]);
    return n;
  });
  const zero = (t) => (t === 'bool' ? 'false' : t === 'real' ? '0.0' : t === 'duration' ? '0ms' : t === 'int' ? '0' : t + '.' + (((M0.enums.find((e) => e.name === t) || {}).members || [])[0] || ''));
  const bdecl = before.map((x) => {
    const v = M0.values.find((y) => y.name === x);
    return '  var SMLB_' + x + ': ' + v.type + ' = ' + zero(v.type) + ';\n';
  }).join('');
  const probe = src.slice(0, end) + '\n' + bdecl + ins.map(([n]) => '  var ' + n + ': bool = false;\n').join('') + '  event SMLPROBE0;\n  transition SMLPROBE1 from ' + top.name + ' on SMLPROBE0 internal priority normal { guard ' + t2 + '; }\n' + src.slice(end);
  let M1;
  try { M1 = modelOf(probe); } catch {
    // the reasons of the compiler (codes and messages, without the offsets of the probe) go with the error, so a caller can say why
    let diagnostics = [];
    try { diagnostics = (compileDpp(probe).diagnostics || []).filter((d) => d.severity === 'error').map((d) => ({ code: d.code, message: d.message })); } catch { diagnostics = []; }
    throw Object.assign(new Unsupported('the expression does not compile in the model: ' + text), { diagnostics });
  }
  const t = M1.transitions.find((x) => x.trigger === 'SMLPROBE0');
  if (!t || !t.guard) throw new Unsupported('the expression ' + text);
  return { ast: t.guard, ins, before };
}

function buildDiagramLayout(source, opts = {}) {
  const r = compileDpp(source, opts);
  if (!r.ok) return { ok: false, diagnostics: r.diagnostics };
  return { ok: true, layout: V53.buildDiagramLayout(r.compilation.ir) };
}

module.exports = { compileDpp, modelOf, propertyAst, buildDiagramLayout };
