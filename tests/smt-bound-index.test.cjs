'use strict';
const test = require('node:test'), assert = require('node:assert/strict');
const { runText } = require('@stateprove/smt');
const R = require('@stateprove/smt/rational');

function indexMatches(s) {
  s.atomsOn.forEach((atoms, x) => {
    const index = s.sortedOn[x];
    for (const [i, upper] of [true, false].entries()) {
      const expected = atoms.filter(v => s.atomOf[v].upper === upper);
      expected.sort((a, b) => R.dcmp(s.atomOf[a].c, s.atomOf[b].c));
      assert.deepEqual(index[i], expected);
    }
  });
}

const initial = '(declare-const x Int)(assert (or (>= x 9) (<= x 6)))(assert (< x 3))(check-sat)';
test('plain propagation leaves the sorted index unbuilt until inspected', () => {
  const { solver, answers } = runText(initial, { sortedScan: false });
  assert.deepEqual(answers, ['sat']);
  assert.ok(solver.implied > 0);
  assert.equal(solver.boundIndex.length, 0);
  indexMatches(solver);
});

test('atoms registered after a sorted scan stay ordered through push and pop', () => {
  const src = initial + '(push 1)(assert (>= x 5))(assert (<= x 12))(check-sat)(pop 1)' +
    '(assert (or (<= x 1) (>= x 4)))(check-sat)';
  const plain = runText(src, { proof: true, sortedScan: false });
  const sorted = runText(src, { proof: true, sortedScan: true });
  assert.deepEqual(sorted.answers, ['sat', 'unsat', 'sat']);
  assert.deepEqual(sorted.answers, plain.answers);
  assert.deepEqual(sorted.solver.proof, plain.solver.proof);
  assert.ok(sorted.solver.boundIndex.some(Boolean));
  indexMatches(sorted.solver);
});

test('compiled control agrees with the SML machine on every leaf and boolean input', () => {
  const { CdclLoop, cdclInitial, cdclStep } = require('../packages/smt/src/cdcl-loop-machine.cjs');
  const events = {
    START:['unsat'], BUDGET:[], ERROR:[], DECIDED:[], RESTARTED:[],
    ASSUMPTION_FALSE:[], COMPLETE:[], PROPAGATED:['conflict'], THEORY:['conflict'],
    BRANCHED:['conflict','top'], ANALYZED:['top'],
  };
  const paths = new Map([[cdclInitial, []]]);
  for (const [leaf, prefix] of paths) for (const [event, params] of Object.entries(events)) {
    for (let mask = 0; mask < 2 ** params.length; mask++) {
      const args = Object.fromEntries(params.map((p, i) => [p, !!(mask & (1 << i))]));
      const m = new CdclLoop();
      m.start();
      for (const pair of prefix) assert.ok(m.dispatch(...pair).ok);
      assert.equal(m.state, leaf);
      const r = m.dispatch(event, args);
      if (!r.ok) {
        assert.equal(r.code, 'EVENT_UNHANDLED');
        assert.throws(() => cdclStep(leaf, event, args), /Invalid CdclLoop step/);
        continue;
      }
      assert.equal(cdclStep(leaf, event, args), m.state);
      if (!paths.has(m.state)) paths.set(m.state, [...prefix, [event, args]]);
    }
  }
  assert.equal(paths.size, 9);
});

test('large scan builds an index only above the threshold without changing the proof', () => {
  const prefix = '(declare-const x Int)(declare-const y Bool)';
  const clauses = Array.from({length: 1024}, (_, i) => '(assert (or y (<= x ' + (i + 1) + ')))');
  for (const n of [1022, 1023]) {
    const text = prefix + clauses.slice(0, n).join('') + '(assert (<= x 0))(check-sat)';
    const plain = runText(text, { proof: true, sortedScan: false });
    const large = runText(text, { proof: true, sortedScan: 'large' });
    assert.deepEqual(large.answers, ['sat']);
    assert.deepEqual(large.solver.proof, plain.solver.proof);
    assert.equal(large.solver.boundIndex.some(Boolean), n === 1023);
  }
});

test('scoped declarations discard old integer bounds, including indexed and logged ones', () => {
  const bounds = Array.from({ length: 1040 }, (_, i) => '(assert (or (<= x ' + i + ') (>= x 0)))').join('');
  const text = '(push 1)(declare-const x Int)' + bounds + '(assert (<= x 1))(check-sat)(pop 1)' +
    '(declare-const x Real)(assert (> x 0))(assert (< x 1))(check-sat)';
  for (const sortedScan of [false, true, 'large']) for (const proof of [false, true]) {
    assert.deepEqual(runText(text, { sortedScan, proof }).answers, ['sat', 'sat']);
    const shadow = '(declare-const x Int)(assert (= x 1))(push 1)(assert (let ((|x| 2)) (= x 1)))(check-sat)(pop 1)(check-sat)';
    assert.deepEqual(runText(shadow, { sortedScan, proof }).answers, ['unsat', 'sat']);
  }
});

test('worker planning caps available concurrency without adding workers', () => {
  const { choosePortfolioStrategy: plan } = require('@stateprove/core');
  assert.deepEqual(plan(8, 2).workers, ['ic3ia']);
  assert.deepEqual(plan(3, 6).workers, ['ic3ia', 'concrete']);
  assert.deepEqual(plan(8, 0).workers, ['ic3ia', 'concrete', 'bmc']);
});

for (const scenario of require('../design/sml/tests/CdclLoop.tests.json').cases) {
  test('CDCL trace '+scenario.id, () => {
    const {cdclInitial, cdclStep} = require('../packages/smt/src/cdcl-loop-machine.cjs');
    let state = cdclInitial;
    for (const op of scenario.operations) {
      if (op.kind === 'dispatch') state = cdclStep(state, op.event, op.arguments || {});
      if (op.expect?.state) assert.equal(state, op.expect.state);
    }
  });
}
