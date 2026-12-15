#!/usr/bin/env node
// Verifies all SML-modeled state machines without requiring SML at runtime:
//   1. Self-dogfooding: proves every design/sml/model/*.dpp with @stateprove/dpp (must be PROVED + overflow NONE)
//   2. Shipped-machine replay: runs design/sml/tests/<Model>.tests.json directly against the shipped *machine.cjs
//   3. Digest freshness: runs design/sml/tools/build-machines.cjs --check-digest
//
// Usage:
//   node scripts/verify-machines.cjs [--verbose]
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const { execFileSync } = require('node:child_process');
const dpp = require('@stateprove/dpp');

const ROOT = path.resolve(__dirname, '..');
const REGISTRY = JSON.parse(fs.readFileSync(path.join(ROOT, 'design/sml/tests/machines.json'), 'utf8'));
const VERBOSE = process.argv.includes('--verbose');

const UNITS = { us: 1, 'µs': 1, 'μs': 1, ms: 1000, s: 1000000, min: 60000000 };
const micros = (d) => {
  if (typeof d === 'number') return d;
  const m = String(d).match(/^(\d+)\s*(us|µs|μs|ms|s|min)$/);
  if (!m) throw new Error('bad duration ' + d);
  return Number(m[1]) * UNITS[m[2]];
};
const typedValue = (v) =>
  v && typeof v === 'object' && 'value' in v ? (v.type === 'duration' ? micros(v.value) : v.value) : v;
const inputs = (o) => {
  const r = {};
  for (const [k, v] of Object.entries(o || {})) {
    r[k] = typeof v === 'string' && /^\d+(us|ms|s|min)$/.test(v) ? micros(v) : v;
  }
  return r;
};

require('./sml-docs.cjs').checkRecords();
let failed = 0;
const suites = require('../design/sml/tests/registry.json').suites;
const expected = REGISTRY.models.map(m=>({
  id:m.name, model:m.model && path.relative(path.join(ROOT,'design/sml'),path.join(ROOT,m.model)).split(path.sep).join('/'),
  path:path.relative(path.join(ROOT,'design/sml'),path.join(ROOT,m.tests)).split(path.sep).join('/')
}));
const byId = (a,b)=>a.id.localeCompare(b.id);
require('node:assert/strict').deepEqual([...suites].sort(byId),expected.sort(byId),'SML suites and shipped machines must match');

// 1. Dogfood: formally prove every SML model with stateprove itself
for (const entry of REGISTRY.models) {
  if (!entry.model) continue;
  const src = fs.readFileSync(path.join(ROOT, entry.model), 'utf8');
  const res = dpp.proveDpp(src, { timeoutMs: 15000 });
  const ov = res.overflow ? res.overflow.result : 'NONE';
  if (res.result !== 'PROVED' || ov !== 'NONE') {
    console.log(`FAIL  prove ${entry.name}: result=${res.result}, overflow=${ov}`);
    failed++;
  } else {
    console.log(`PROVED  ${entry.name} (overflow: ${ov}, ${res.ms}ms)`);
  }
}

// 2. Run dpp-test-1 model test suites directly against shipped generated machines
let total = 0;
let caseFailed = 0;
for (const entry of REGISTRY.models) {
  const mod = require(path.join(ROOT, entry.output));
  const Machine = mod[entry.name + 'Machine'] || mod[entry.name];
  if (typeof Machine !== 'function') {
    console.log(`FAIL  ${entry.name}: ${entry.output} exports no ${entry.name}Machine`);
    failed++;
    continue;
  }
  const suitePath = path.join(ROOT, entry.tests);
  if (!fs.existsSync(suitePath)) {
    console.log(`FAIL  ${entry.name}: missing test suite ${entry.tests}`);
    failed++;
    continue;
  }
  const suite = JSON.parse(fs.readFileSync(suitePath, 'utf8'));
  for (const c of suite.cases) {
    total++;
    const m = new Machine();
    let problem = null;
    c.operations.forEach((op, i) => {
      if (problem) return;
      let r;
      if (op.kind === 'start') r = m.start(inputs(op.inputs));
      else if (op.kind === 'dispatch') r = m.dispatch(op.event, op.arguments || {});
      else if (op.kind === 'advance') r = m.advance(micros(op.duration));
      else if (op.kind === 'setInputs') r = m.setInputs(inputs(op.inputs));
      else { problem = `op ${i}: unsupported ${op.kind}`; return; }
      const exp = op.expect || { code: 'OK' };
      const code = r.code || (r.ok ? 'OK' : 'ERROR');
      if ((exp.code || 'OK') !== code) {
        problem = `op ${i} (${op.kind} ${op.event || ''}): code ${code}, expected ${exp.code || 'OK'}`;
        return;
      }
      if (exp.state && m.state !== exp.state) {
        problem = `op ${i}: state ${m.state}, expected ${exp.state}`;
        return;
      }
      for (const [k, v] of Object.entries(exp.variables || {})) {
        if (m.v[k] !== typedValue(v)) {
          problem = `op ${i}: ${k} = ${JSON.stringify(m.v[k])}, expected ${JSON.stringify(typedValue(v))}`;
          return;
        }
      }
    });
    if (problem) {
      caseFailed++;
      failed++;
      console.log(`FAIL  ${entry.name} / ${c.id}: ${problem}`);
    } else if (VERBOSE) {
      console.log(`PASS  ${entry.name} / ${c.id}`);
    }
  }
}
console.log(`${total - caseFailed}/${total} model test cases pass on the shipped machines`);

// 3. Verify contracts, io-manifest, and test origin-declarations (SML-free structural check)
for (const entry of REGISTRY.models) {
  const cPath = path.join(ROOT, 'design/sml/model', entry.name + '.contracts.json');
  const ioPath = path.join(ROOT, 'design/sml/model', entry.name + '.io-manifest.json');
  const oPath = path.join(ROOT, 'design/sml/tests', entry.name + '.origin-declarations.json');
  for (const [label, p] of [['contracts', cPath], ['io-manifest', ioPath], ['origin-declarations', oPath]]) {
    if (!fs.existsSync(p)) {
      console.log(`FAIL  ${entry.name}: missing ${label} (${path.relative(ROOT, p)})`);
      failed++;
    }
  }
  if (fs.existsSync(cPath)) {
    const raw = fs.readFileSync(cPath, 'utf8');
    if (/"TODO"/.test(raw)) {
      console.log(`FAIL  ${entry.name}: contracts.json still contains TODO`);
      failed++;
    }
  }
  if (fs.existsSync(oPath) && fs.existsSync(path.join(ROOT, entry.tests))) {
    const origins = JSON.parse(fs.readFileSync(oPath, 'utf8')).cases || {};
    const suite = JSON.parse(fs.readFileSync(path.join(ROOT, entry.tests), 'utf8')).cases || [];
    for (const tc of suite) {
      if (!origins[tc.id]) {
        console.log(`FAIL  ${entry.name}: test case '${tc.id}' missing in origin-declarations.json`);
        failed++;
      }
    }
  }
}
console.log('contracts, io-manifests, and test origin-declarations verified');

// 4. Verify embedded SHA-256 digests match the .dpp models (SML-free)
try {
  execFileSync(process.execPath, [path.join(ROOT, 'design/sml/tools/build-machines.cjs'), '--check-digest'], {
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  console.log('model and distribution digests verified');
} catch (e) {
  console.log(String(e.stdout || e.stderr || e.message));
  failed++;
}

process.exit(failed ? 1 : 0);
