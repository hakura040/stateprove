'use strict';
// Counterexample replay on any StepEngineFactory (zero V53/.dpp coupling).
const { fpValue } = require('./smt-encoder.cjs');

function replay(engineFactory, M, E, cx) {
  const s = engineFactory.createSession(), val = (t, x) => { if (x == null) return undefined; const v = x.replace(/[()\s]/g, ' ').trim(); if (t === 'bool') return x === 'true';
    if (E.enums[t]) return E.enums[t][Number(v)]; if (t === 'string') return E.strList[Number(v)] !== undefined ? E.strList[Number(v)] : '__s' + Number(v); const neg = /^\(- /.test(x), num = Number(x.replace(/[()-]/g, '').trim().split(/\s+/)[0]); if (t === 'real' && /^\((fp|_) /.test(x.trim())) { const d = fpValue(x); return d === null || !Number.isFinite(d) ? undefined : d; } if (t === 'real') { const numOf = (s) => Number(s.replace(/[()]/g, '').replace(/-\s+/, '-')); const m = /\(\/ (\(-\s*\S+\)|\S+) (\(-\s*\S+\)|\S+)\)/.exec(x); return m ? (numOf(m[1]) / numOf(m[2])) * (/^\(-\s*\(\//.test(x.trim()) ? -1 : 1) : numOf(x); } return neg ? -num : num; };
  const init = Object.fromEntries(E.inputs.map((v) => [v.name, val(v.type, cx.get('|init#' + v.name + '|'))]).filter(([, x]) => x !== undefined));
  const st0 = s.start(init), steps = [{ op: 'start', inputs: init, code: st0.code }];
  // a run that fails at the start (an entry, or with big-step the invariants of the initial leaf) is replayed by the start alone
  if (st0.ok === false && !st0.rejected) return { steps, failed: true, code: st0.code, message: st0.message || (st0.diagnostic && st0.diagnostic.message) };
  for (const { op } of cx.path) {
    let r, d;
    if (op.kind === 'event') { const e = M.events.find((x) => x.name === op.event), a = Object.fromEntries(e.parameters.map((q) => [q.name, val(q.type, cx.get(op.params[q.name]))])), p = op.inputs ? Object.fromEntries(E.inputs.map((v) => [v.name, val(v.type, cx.get(op.inputs[v.name]))])) : undefined;
      if (p && Object.keys(p).length) { const rp0 = s.setInputs(p); if (!rp0.ok && !rp0.rejected) { r = rp0; } else { r = s.dispatch(op.event, a); } } else { r = s.dispatch(op.event, a); } d = { op: 'dispatch', event: op.event, args: a, ...(p ? { inputs: p } : {}) }; }
    else if (op.kind === 'accel') { // the step of k rounds is the event k times (the loop reads no argument: any value of its type)
      const e = M.events.find((x) => x.name === op.event), a = Object.fromEntries(e.parameters.map((q) => [q.name, q.type === 'bool' ? false : q.type === 'string' ? (E.strList[0] || '') : E.enums[q.type] ? E.enums[q.type][0] : 0])), n = Number(val('int', cx.get(op.k)));
      for (let q = 0; q < n; q += 1) { r = s.dispatch(op.event, a); if (!r.ok) break; } d = { op: 'dispatch', event: op.event, args: a, times: n }; }
    else if (op.kind === 'set') { const p = Object.fromEntries(E.inputs.map((v) => [v.name, val(v.type, cx.get(op.inputs[v.name]))])); r = s.setInputs(p); d = { op: 'setInputs', inputs: p }; }
    else { const n = val('int', cx.get(op.d)); r = s.advance(n); d = { op: 'advance', d: n }; }
    steps.push({ ...d, code: r.code, ok: r.ok }); if (!r.ok && !r.rejected) return { steps, failed: true, code: r.code, message: r.message || (r.diagnostic && r.diagnostic.message) }; }
  return { steps, failed: false }; }

module.exports = { replay };
