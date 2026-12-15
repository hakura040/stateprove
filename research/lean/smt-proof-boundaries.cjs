'use strict';

const assert = require('node:assert/strict');
const { join, resolve } = require('node:path');
const path = resolve(process.env.SML_PROOF_SMT_DIR ?? join(__dirname, '../../packages/smt/src'));
const { runText } = require(join(path, 'smt.cjs'));
const { checkProof } = require(join(path, 'check-unsat.cjs'));

function check(source) {
  const { answers, solver } = runText(source, { proof: true });
  assert.deepEqual(answers, ['unsat']);
  assert.equal(checkProof(solver.proof).ok, true);
  const list = solver.proof.log;
  return { final: list.findLast(entry => entry.k === 'final').lits, list, proof: solver.proof };
}

const premise = '(declare-const a Bool) (assert a)';
assert.deepEqual(runText(premise + ' (check-sat)').answers, ['sat']);
const conditional = check(premise + ' (check-sat-assuming ((not a)))');
assert.equal(conditional.final.length, 1);
// The final clause is true in the satisfying model a = true. Its negation
// is the extra assumption of this specific query.
assert.deepEqual(conditional.list.filter(entry => entry.k === 'input').map(entry => entry.lits),
  [conditional.final]);
const assumptions = conditional.final.map(literal => -literal);
assert.equal(checkProof(conditional.proof, { assumptions }).ok, true);
assert.equal(checkProof(conditional.proof, { assumptions: [] }).ok, false);
assert.equal(checkProof(conditional.proof, { assumptions: conditional.final }).ok, false);

const unconditional = check(premise + ' (assert (not a)) (check-sat)');
assert.deepEqual(unconditional.final, []);
assert.equal(checkProof(unconditional.proof, { assumptions: [] }).ok, true);

const learned = check(`
  (declare-const a Bool) (declare-const b Bool)
  (assert (or a b)) (assert (or a (not b)))
  (assert (or (not a) b)) (assert (or (not a) (not b)))
  (check-sat)`);
assert(learned.list.some(entry => entry.k === 'learned'));
assert.deepEqual(learned.final, []);

const parity = check(`
  (declare-const x Int) (declare-const y Int)
  (assert (= (+ x y) 1)) (assert (= x y)) (check-sat)`);
assert(parity.list.some(entry => entry.k === 'int'));
assert.deepEqual(parity.final, []);
assert.deepEqual(runText(`
  (declare-const x Real) (declare-const y Real)
  (assert (= (+ x y) 1)) (assert (= x y)) (check-sat)`).answers, ['sat']);

console.log(JSON.stringify({
  assumptionFreeInputSatisfiable: true, conditionalFinal: conditional.final,
  unconditionalFinal: unconditional.final, learnedClauses: learned.list.filter(e => e.k === 'learned').length,
  parityRequiresIntegers: true, explicitAssumptionsChecked: true
}));

function rupLog(log) {
  return { atoms: {}, ints: {}, log };
}

const watchedLog = rupLog([
  { k: 'input', lits: [3, -3] },
  { k: 'input', lits: [-1, 2, 2] },
  { k: 'input', lits: [-1, -2] },
  { k: 'learned', lits: [-1] },
  { k: 'final', lits: [-1] }
]);
const exported = checkProof(watchedLog, { assumptions: [1], recordRup: true });
assert.equal(exported.ok, true);
assert.deepEqual(exported.rupTraces, [
  { at: 3, roots: [], units: [{ index: 1, other: 2, failed: -1, tail: [] }],
    closing: { kind: 'watchedConflict', reason: { index: 2, other: -2, failed: -1, tail: [] } } },
  { at: 4, roots: [[3, -1]], units: [], closing: { kind: 'assumptionConflict', lit: -1 } }
]);
assert.equal(Object.hasOwn(checkProof(watchedLog, { assumptions: [1] }), 'rupTraces'), false);

const watchedAtRoot = rupLog([
  { k: 'input', lits: [-1, 2] },
  { k: 'input', lits: [-1, -2] },
  { k: 'input', lits: [1] },
  { k: 'input', lits: [3] },
  { k: 'final', lits: [] }
]);

const strictArithmetic = {
  atoms: {
    1: { lin: [[0, '1']], op: '<', c: '0', allInt: false },
    2: { lin: [[0, '1']], op: '>=', c: '0', allInt: false }
  },
  ints: {},
  log: [
    { k: 'theory', lits: [-1, -2] },
    { k: 'input', lits: [1] },
    { k: 'input', lits: [2] },
    { k: 'final', lits: [] }
  ]
};
const arithmetic = checkProof(strictArithmetic, { recordArithmetic: true });
assert.equal(arithmetic.ok, true);
assert.deepEqual(arithmetic.arithmeticTraces, [
  { at: 0, steps: [{ kind: 'pair', column: '0', positive: 0, negative: 1 }], conclusion: 2 }
]);
assert.equal(Object.hasOwn(checkProof(strictArithmetic), 'arithmeticTraces'), false);

// Replay exported arithmetic lemmas and Boolean propagation reasons
// against the original atom table and chronological clause database.
const replayOption = process.argv.indexOf('--lean-replay');
if (replayOption >= 0) {
  const { writeFileSync } = require('node:fs');
  const replayFile = process.argv[replayOption + 1];
  assert(replayFile, 'Pass an output path after --lean-replay');
  const lit = (id) => {
    assert(Number.isSafeInteger(id) && id !== 0);
    return '⟨' + Math.abs(id) + ', ' + (id > 0) + '⟩';
  };
  const list = (items) => '[' + items.join(', ') + ']';
  const clause = (lits) => list(lits.map(lit));
  const index = (id) => {
    assert(Number.isSafeInteger(id) && id >= 0);
    return String(id);
  };
  const reason = (step) => '⟨' + [index(step.index), lit(step.other), lit(step.failed), clause(step.tail)].join(', ') + '⟩';
  const rat = (value) => {
    const parts = /^(-?\d+)(?:\/(\d+))?$/.exec(value);
    assert(parts);
    return '((' + parts[1] + ' : Rat) / ' + (parts[2] ?? '1') + ')';
  };
  const comparison = new Map([['<=', '.le'], ['<', '.lt'], ['>=', '.ge'], ['>', '.gt']]);
  function encodeAtoms(proof) {
    const ids = Object.keys(proof.atoms).map(Number);
    const variables = [...new Set(ids.flatMap(id => proof.atoms[id].lin.map(([variable]) => String(variable))))];
    const column = (id) => {
      const found = variables.indexOf(String(id));
      assert(found >= 0);
      return index(found);
    };
    const atoms = ids.reduceRight((rest, id) => {
      const atom = proof.atoms[id];
      const coefficients = atom.lin.reduceRight((other, [variable, coeff]) =>
        'if i.val = ' + column(variable) + ' then ' + rat(coeff) + ' else ' + other, '0');
      const cmp = comparison.get(atom.op);
      assert(cmp);
      return 'if id = ' + index(id) + ' then some ⟨(fun i => ' + coefficients + '), ' +
        rat(atom.c) + ', ' + cmp + '⟩ else ' + rest;
    }, 'none');
    const integral = variables.flatMap((variable, i) => proof.ints[variable] === true ? [index(i)] : []);
    return {
      column,
      table: '((fun ' + (ids.length ? 'id' : '_') + ' => ' + atoms + ') : Nat → Option (Atom ' + index(variables.length) + '))',
      sorts: '(fun i => (' + list(integral) + ' : List Nat).contains i.val)'
    };
  }

  function arithmeticSteps(trace, column) {
    return list(trace.steps.map(step => {
      if (step.kind === 'pair') return '.pair ' + column(step.column) + ' ' + index(step.positive) + ' ' + index(step.negative);
      assert.equal(step.kind, 'round');
      assert(/^\d+$/.test(step.divisor));
      return '.round ' + rat(step.multiplier) + ' ' + step.divisor + ' ' + index(step.parent);
    }));
  }

  function rupProof(candidate, trace) {
    const roots = list(trace.roots.map(([at, assigned]) => '(' + index(at) + ', ' + lit(assigned) + ')'));
    const closing = trace.closing;
    let term;
    if (closing.kind === 'watchedConflict') term = '.conflict ' + reason(closing.reason);
    else if (closing.kind === 'clauseConflict') term = '.clauseConflict ' + index(closing.index);
    else {
      assert.equal(closing.kind, 'assumptionConflict');
      // Lean checks the clash during argument preparation.
      term = '.clash ' + lit(closing.lit);
    }
    for (const unit of trace.units.slice().reverse()) term = '.unit ' + reason(unit) + ' (' + term + ')';
    return '⟨' + [clause(candidate), roots, term].join(', ') + '⟩';
  }

  const replayLines = [];
  const fixtures = [
    [conditional.proof, assumptions], [unconditional.proof, []], [learned.proof, []],
    [parity.proof, []], [watchedLog, [1]], [watchedAtRoot, []], [strictArithmetic, []]
  ];
  for (const [proof, queryAssumptions] of fixtures) {
    const result = checkProof(proof, { assumptions: queryAssumptions, recordRup: true, recordArithmetic: true });
    assert.equal(result.ok, true);
    assert.equal(result.rupTraces.length, result.learned + result.finals);
    assert.equal(result.arithmeticTraces.length, result.theory + result.int);
    const rups = new Map(result.rupTraces.map(trace => [trace.at, trace]));
    const deductions = new Map(result.arithmeticTraces.map(trace => [trace.at, trace]));
    const finalIndex = proof.log.findLastIndex(entry => entry.k === 'final');
    assert(finalIndex >= 0);
    const { table, sorts, column } = encodeAtoms(proof);
    const prefix = proof.log.slice(0, finalIndex);
    const inputs = list(prefix.filter(entry => entry.k === 'input').map(entry => clause(entry.lits)));
    const entries = prefix.flatMap((entry, at) => {
      if (entry.k === 'input') return ['.input ' + clause(entry.lits)];
      if (entry.k === 'learned') return ['.learned ' + rupProof(entry.lits, rups.get(at))];
      if (entry.k === 'final') return [];
      assert(['theory', 'int'].includes(entry.k));
      const trace = deductions.get(at);
      return ['.theory ' + clause(entry.lits) + ' ' + arithmeticSteps(trace, column) + ' ' + index(trace.conclusion)];
    });
    const final = rupProof(proof.log[finalIndex].lits, rups.get(finalIndex));
    const checker = 'checkChronologicalUnsat ' + table + ' ' + sorts;
    const invocation = (given, query, log = entries) => [checker, given, clause(query), list(log), final].join(' ');
    replayLines.push('#guard ' + invocation(inputs, queryAssumptions));
    if (proof === conditional.proof) {
      replayLines.push('#guard !(' + invocation(inputs, []) + ')');
      replayLines.push('#guard !(' + invocation('[]', queryAssumptions) + ')');
    }
    if (proof === conditional.proof || proof === unconditional.proof) {
      // The original queries declare one Boolean variable a. The
      // conditional query asserts a and assumes ¬a. The other asserts both.
      const source = proof === conditional.proof
        ? '⟨[.input 1], [.neg (.input 1)]⟩'
        : '⟨[.input 1, .neg (.input 1)], []⟩';
      const binding = ['SourceBinding.checkNumericQueryUnsat ([] : List (Option (Atom 0)))',
        '(fun _ => false) 0 2 [] []', source, inputs, list(entries), final].join(' ');
      replayLines.push('#guard ' + binding);
    }
    if (proof === strictArithmetic) {
      const wrongTheory = '.theory ' + clause(prefix[0].lits) + ' [] 2';
      replayLines.push('#guard !(' + invocation(inputs, [], [wrongTheory, ...entries.slice(1)]) + ')');
    }
  }
  writeFileSync(replayFile, ['import SML_SMT_Certificate',
    'open SML.SMTCertificate', ...replayLines, ''].join('\n'));
  console.log('Exported ' + fixtures.length + ' complete SMT query logs for Lean replay.');
}
