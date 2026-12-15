'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const { Solver } = require('@stateprove/smt');
const R = require('@stateprove/smt/rational');

for (const gap of [false, true]) {
  test('watch conflict preserves the unread suffix and reasons, gap=' + gap, () => {
    const s = new Solver();
    const [a,b,c,d,e,f] = Array.from({ length: 6 }, () => s.newVar());
    if (gap) {
      s.addClause([-a, f]);
      s.clauses.at(-1).deleted = true;
      s.addClause([-a, b, f]);
    }
    s.addClause([-a, c]);
    s.addClause([-a, b]);
    s.addClause([-a, d]);
    s.addClause([-a, e]);
    const expected = s.clauses.slice(-4);
    s.enqueue(a, null);
    s.enqueue(-b, null);
    assert.deepEqual(s.propagate(), [b, -a]);
    assert.deepEqual(s.watch[s.wi(a)], expected);
    assert.equal(s.reason[c], expected[0]);
    assert.equal(s.val(d), 0);
    if (gap) assert.equal(s.watch[s.wi(-f)].at(-1), s.clauses[1]);
  });
}

test('short clauses eliminate complements and duplicates before propagation', () => {
  const s = new Solver(), a = s.newVar();
  assert.equal(s.addClause([a, -a]), true);
  assert.equal(s.val(a), 0);
  assert.equal(s.addClause([a, a]), true);
  assert.equal(s.val(a), 1);
  assert.equal(s.addClause([-a, -a]), false);
});

test('rational and delta ordering is exact beyond Number precision', () => {
  const n = 1n << 120n;
  for (const x of [n, -n]) {
    const a = R.q(x, 7n), b = R.q(x + 1n, 7n);
    assert.equal(R.cmp(a, b), -1);
    assert.equal(R.dcmp(R.D(a), R.D(b)), -1);
    assert.equal(R.dcmp(R.D(a, b), R.D(a, a)), 1);
    assert.equal(R.dcmp(R.D(a), R.D(a)), 0);
  }
});

test('a true binary partner blocks a swap; after backtrack it becomes the reason', () => {
  for (const sign of [1, -1]) {
    const s = new Solver(), a = s.newVar(), b = sign * s.newVar();
    s.addClause([-a, b]);
    const c = s.clauses[0];
    s.newLevel();
    s.enqueue(b, null);
    s.enqueue(a, null);
    assert.equal(s.propagate(), null);
    assert.deepEqual(c.lits, [-a, b]);
    s.cancelUntil(0);
    s.enqueue(a, null);
    assert.equal(s.propagate(), null);
    assert.equal(s.reason[Math.abs(b)], c);
    assert.deepEqual(c.lits, [b, -a]);
  }
});
