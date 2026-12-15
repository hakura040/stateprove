'use strict';
const BV = require('./bitvec.cjs');
class Unsupported extends Error { constructor(m) { super(m); this.code = 'SMT_UNSUPPORTED'; } }

// ---------------- s-expressions ----------------
function sexprs(text) {
  const out = [], stack = [[]]; let i = 0;
  while (i < text.length) {
    const c = text[i];
    if (c === ';') { while (i < text.length && text[i] !== '\n') i++; continue; }
    if (c === '(') { stack.push([]); i++; continue; }
    if (c === ')') { const t = stack.pop(); if (!stack.length) throw new Error('smt: unbalanced )'); stack[stack.length - 1].push(t); i++; continue; }
    if (/\s/.test(c)) { i++; continue; }
    // (solver analysis report 3.2): an unterminated |symbol| or "string" is refused (before: an endless loop); "" inside a string is one "
    if (c === '|') { const j = text.indexOf('|', i + 1); if (j < 0) throw new Error('smt: unterminated |symbol|'); stack[stack.length - 1].push(text.slice(i, j + 1)); i = j + 1; continue; }
    if (c === '"') { let j = i + 1; for (;;) { if (j >= text.length) throw new Error('smt: unterminated "string"'); if (text[j] === '"') { if (text[j + 1] === '"') { j += 2; continue; } break; } j++; } stack[stack.length - 1].push(text.slice(i, j + 1)); i = j + 1; continue; }
    let j = i; while (j < text.length && !/[\s();]/.test(text[j])) j++; // a ; ends a token too (x;c was the name x;c)
    stack[stack.length - 1].push(text.slice(i, j)); i = j;
  }
  if (stack.length !== 1) throw new Error('smt: unbalanced (');
  return stack[0];
}

// SMT-LIB text: run the commands; returns the answers of check-sat in order
function runText(Solver, text, opts = {}) {
  // Keep solver-internal encoded names untouched. SMT-LIB |x| and x
  // denote the same simple symbol, including in let and function binders.
  function normalize(token) {
    if (Array.isArray(token)) return token.map(normalize);
    if (!/^\|[a-zA-Z_~!@$%^&*+=<>.?/-][a-zA-Z0-9_~!@$%^&*+=<>.?/-]*\|$/.test(token)) return token;
    const symbol = token.slice(1,-1);
    if (/^(?:true|false|let|forall|exists|as|match|par|_|!|-?[0-9]+(?:[.][0-9]+)?)$/.test(symbol)) return token;
    return symbol;
  }
  let S = new Solver(opts);
  const out = [], asserted = [], marks = [], active = [];
  function apply(cmd) {
    const [h, ...a] = cmd;
    if (h === 'push') { S.push(); return; }
    if (h !== 'assert' && (S.names.has(a[0]) || S.funs.has(a[0]) || S.defs.has(a[0])))
      throw new Unsupported('duplicate declaration ' + a[0]);
    if (h === 'declare-fun') { if (a[1].length) { const ok = (x) => Solver.okSort(x), as = a[1].map(BV.sortName), r = BV.sortName(a[2]);
      if (!as.every(ok) || !ok(r)) throw new Unsupported('a function of sorts ' + a[1] + ' -> ' + a[2]); S.declareFun(a[0], as, r); } else S.declare(a[0], a[2]); return; }
    if (h === 'declare-const') { S.declare(a[0], a[1]); return; }
    if (h === 'define-fun') { S.defineFun(a[0], a[1], a[2], a[3]); return; }
    if (h === 'assert') { const t = S.term(a[0]); asserted.push(t); S.assert(t); return; }
  }
  for (const raw of sexprs(text)) {
    const cmd = normalize(raw);
    const [h, ...a] = cmd;
    if (h === 'set-option' && a[0] === ':global-declarations' && a[1] !== 'false')
      throw new Unsupported('global declarations');
    if (h === 'exit') break;
    if (['set-logic','set-option','set-info','get-info'].includes(h)) continue;
    if (['declare-fun','declare-const','define-fun','assert'].includes(h)) {
      apply(cmd);
      if (h !== 'assert' && marks.length) marks[marks.length-1].declared = true;
      active.push(cmd);
      continue;
    }
    if (h === 'push' || h === 'pop') {
      const n = Number(a[0] ?? 1);
      if (!Number.isSafeInteger(n) || n < 0 || (h === 'pop' && n > marks.length))
        throw new Unsupported(h + ' ' + a[0]);
      if (h === 'push') {
        for (let i=0;i<n;i++) {
          marks.push({length:active.length, count:asserted.length, declared:false});
          active.push(['push']);
          S.push();
        }
      } else if (n) {
        const removed = marks.splice(marks.length-n,n);
        active.length = removed[0].length;
        // A scoped declaration can leave interned terms and theory caches.
        // Rebuild only in that case. Assertion-only scopes keep incremental solving.
        if (removed.some(m=>m.declared)) {
          S = new Solver(opts);
          asserted.length = 0;
          for (const saved of active) apply(saved);
        } else {
          for (let i=0;i<n;i++) S.pop();
          asserted.length = removed[0].count;
        }
      }
      continue;
    }
    if (h === 'check-sat') { out.push(S.check()); continue; }
    if (h === 'check-sat-assuming') { out.push(S.check(a[0].map((x) => S.term(x)))); continue; }
    if (h === 'get-model' || h === 'get-value' || h === 'get-unsat-core') continue;
    throw new Unsupported('the command ' + h);
  }
  return { answers: out, solver: S, asserted };
}

module.exports = { Unsupported, sexprs, runText };
