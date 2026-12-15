'use strict';
// Property condition parser used by lean-gen.cjs (extracted from SML explore.cjs).
function fail(code, detail) {
  return Object.assign(new Error(code + ': ' + detail), { code, detail });
}

function tokens(text) {
  const out = [];
  const re = /\s*(?:(\d+(?:\.\d+)?)|("(?:[^"\\]|\\.)*")|(==|!=|<=|>=|<|>|\+|-|\(|\))|([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)?))/y;
  let i = 0;
  const s = String(text);
  while (i < s.length) {
    if (/^\s*$/.test(s.slice(i))) break;
    re.lastIndex = i;
    const m = re.exec(s);
    if (!m) throw fail('EXPLORE_PROPERTY_INVALID', 'cannot read the condition at ' + i + ': ' + s.slice(i, i + 20));
    i = re.lastIndex;
    out.push(
      m[1] ? { k: 'num', v: Number(m[1]) }
        : m[2] ? { k: 'str', v: JSON.parse(m[2]) }
          : m[3] ? { k: 'op', v: m[3] }
            : ['AND', 'OR', 'NOT'].includes(m[4]) ? { k: 'op', v: m[4] }
              : m[4] === 'true' || m[4] === 'false' ? { k: 'bool', v: m[4] === 'true' }
                : { k: 'name', v: m[4] }
    );
  }
  return out;
}

function parse(text) {
  const T = tokens(text);
  let p = 0;
  const peek = () => T[p];
  const eat = (v) => { if (T[p] && T[p].k === 'op' && T[p].v === v) { p++; return true; } return false; };
  const or = () => { let a = and(); while (eat('OR')) a = { op: 'OR', a, b: and() }; return a; };
  const and = () => { let a = not(); while (eat('AND')) a = { op: 'AND', a, b: not() }; return a; };
  const not = () => (eat('NOT') ? { op: 'NOT', a: not() } : cmp());
  const cmp = () => { const a = sum(); for (const o of ['==', '!=', '<=', '>=', '<', '>']) if (eat(o)) return { op: o, a, b: sum() }; return a; };
  const sum = () => { let a = atom(); for (;;) { if (eat('+')) a = { op: '+', a, b: atom() }; else if (eat('-')) a = { op: '-', a, b: atom() }; else return a; } };
  const atom = () => {
    const t = peek();
    if (!t) throw fail('EXPLORE_PROPERTY_INVALID', 'the condition ends too early');
    if (eat('(')) { const e = or(); if (!eat(')')) throw fail('EXPLORE_PROPERTY_INVALID', 'a ")" is missing'); return e; }
    if (eat('-')) return { op: 'neg', a: atom() };
    p++;
    if (t.k === 'op') throw fail('EXPLORE_PROPERTY_INVALID', 'unexpected ' + t.v);
    return t.k === 'name' ? { name: t.v } : { value: t.v };
  };
  const e = or();
  if (p !== T.length) throw fail('EXPLORE_PROPERTY_INVALID', 'unexpected ' + JSON.stringify(T[p].v));
  return e;
}

module.exports = { parse };
