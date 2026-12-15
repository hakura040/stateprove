'use strict';
const fs = require('node:fs');
const { generate } = require('./models.cjs');
const { compare, shrink } = require('./check.cjs');
const versions = { xstate: require('xstate/package.json').version,
  reference: require('xstate-reference/package.json').version, node: process.version };

function check(spec) {
  try { return compare(spec); }
  catch (e) { return { kind: 'exception-' + e.name, message: e.message }; }
}
function main() {
  if (process.argv[2] === '--replay') {
    const { minimal } = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
    const failure = check(minimal);
    console.log(JSON.stringify({ ...versions, failure }, null, 2));
    return failure ? 1 : 0;
  }
  const count = Number(process.argv[2] ?? 10000);
  const first = Number(process.argv[3] ?? 0);
  if (!Number.isSafeInteger(count) || count <= 0 || !Number.isSafeInteger(first) ||
      first < 0 || count + first > 2 ** 32) throw new Error('Expected count and start seed in uint32 range');
  const families = {};
  const start = performance.now();
  for (let seed = first; seed < first + count; seed++) {
    const spec = generate(seed);
    const failure = check(spec);
    if (failure) {
      const minimal = shrink(spec, s => check(s)?.kind === failure.kind);
      const file = 'xstate-failure-' + seed + '-' + Date.now() + '.json';
      fs.writeFileSync(file, JSON.stringify({ ...versions, seed, spec, failure,
        minimal, reducedFailure: check(minimal) }, null, 2), { flag: 'wx' });
      console.error('Mismatch at seed ' + seed + ': ' + failure.kind + '. Replay with npm run fuzz:xstate -- --replay ' + file);
      return 1;
    }
    families[spec.family] = (families[spec.family] || 0) + 1;
  }
  console.log(JSON.stringify({ ...versions, first, count, families, mismatches: 0,
    elapsedMs: Math.round(performance.now() - start) }, null, 2));
  return 0;
}
process.exitCode = main();
