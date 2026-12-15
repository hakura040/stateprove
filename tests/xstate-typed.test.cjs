'use strict';
const { test } = require('node:test');
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { renderTrace } = require('../packages/cli/src/trace-html.cjs');
const { loadTypedMachine } = require('../packages/cli/src/typed-machine.cjs');

test('typed CLI validates and renders an actor-checked witness', () => {
  const child = spawnSync(process.execPath, ['packages/cli/bin/stateprove.cjs',
    'examples/xstate-typed.ts', '--explore', 'examples/xstate-typed.json', '--trace-html'],
  { cwd: require('node:path').resolve(__dirname, '..'), encoding: 'utf8' });
  assert.equal(child.status, 0, child.stderr);
  assert.match(child.stdout, /TARGET_REACHED/);
  assert.match(child.stdout, /PAY/);
  assert.match(child.stdout, /matched/);
});

test('wrong event payload is a compiler error', () => {
  assert.throws(() => loadTypedMachine(require.resolve('../examples/xstate-typed.ts'),
    [{ type: 'PAY', amount: 'wrong' }]), /TS2322/);
});

test('timeline links cycles and escapes untrusted strings', () => {
  const html = renderTrace({ result: 'FAILS', code: 'RESPONSE_CYCLE', states: 1, transitions: 1,
    cycleStart: 0, trace: [{ event: null, value: '<script>', context: { x: '</pre>' } },
      { event: { type: '<img>' }, value: 'a' }] });
  assert.match(html, /href="#step-0"/);
  assert.doesNotMatch(html, /<script>|<img>/);
  assert.match(html, /&lt;script&gt;/);
});

test('verify generates all enum, boolean, optional and union payloads', () => {
  const { verifyTyped } = require('../packages/cli/src/verify-typed.cjs');
  const r = verifyTyped(require.resolve('../examples/xstate-finite.ts'), {});
  assert.equal(r.result, 'EXHAUSTED');
  assert.equal(r.inferred.finite, true);
  assert.equal(r.inferred.events.length, 7);
  assert.ok(r.inferred.events.some(e => e.type === 'CANCEL' && !Object.hasOwn(e, 'reason')));
  assert.deepEqual(r.inferred.unreached, ['checkout.abandoned']);
  assert.match(r.inferred.context.currency, /JPY/);
});

test('open numeric domains sample guard boundaries and stay inconclusive', () => {
  const { verifyTyped } = require('../packages/cli/src/verify-typed.cjs');
  const r = verifyTyped(require.resolve('../examples/xstate-typed.ts'), {});
  assert.equal(r.code, 'SAMPLED_EVENT_DOMAIN');
  assert.equal(r.inferred.unreached,undefined);
  assert.ok(r.coverage.report.nodes.every(n=>n.status!=='unreached'));
  assert.equal(r.coverage.exhaustive, false);
  assert.deepEqual(r.inferred.sampledFields, ['event.amount']);
  assert.deepEqual(r.inferred.events.filter(e => e.type === 'PAY').map(e => e.amount), [-1,0,1]);
});

test('project discovery resolves ESM, paths, setup, overrides and separate guards', () => {
  const { verifyDirectory } = require('../packages/cli/src/verify-typed.cjs');
  const report = verifyDirectory(require('node:path').resolve(__dirname, '../examples/project'), {});
  assert.deepEqual(report.skipped, ['lib/rules.ts']);
  const [r] = report.reports;
  assert.equal(r.result, 'EXHAUSTED', r.message);
  assert.equal(r.states, 2);
  assert.deepEqual(r.inferred.observedRanges.paid, { min: 0, max: 25 });
  assert.ok(r.inferred.locations.some(p => p.kind === 'assign' && p.line > 0));
});

test('finite intersections and optional readonly tuples preserve lengths and payloads',()=>{
  const {verifyTyped}=require('../packages/cli/src/verify-typed.cjs');
  const result=verifyTyped(require.resolve('../examples/xstate-tuples.ts'),{});
  assert.equal(result.result,'EXHAUSTED');
  assert.equal(result.states,2);
  assert.equal(result.inferred.finite,true);
  const events=result.inferred.events;
  assert.equal(events.length,25);
  assert.equal(events.filter(e=>e.point?.length===2).length,8);
  assert.equal(events.filter(e=>e.point?.length===3).length,16);
  assert.equal(new Set(events.map(e=>JSON.stringify(e))).size,25);
  assert.deepEqual(events,JSON.parse(JSON.stringify(events)));
});

test('tuple inference respects the candidate budget and rejects open rest elements',()=>{
  const ts=require('typescript');
  const {infer}=require('../packages/cli/src/infer.cjs');
  function inspect(payload) {
    const options={types:[],strict:true,exactOptionalPropertyTypes:true};
    const host=ts.createCompilerHost(options);
    const file=require('node:path').resolve('virtual-event.ts').replace(/\\/g,'/');
    const read=host.readFile.bind(host);
    host.readFile=name=>name.replace(/\\/g,'/')===file ? 'type Context = {}; type Events = {type:"GO", data:'+payload+'}' : read(name);
    return infer(ts.createProgram([file],options,host),file,file,ts);
  }
  assert.throws(()=>inspect('[0,...string[]]'),/Open tuple/);
  assert.throws(()=>inspect('['+Array(10).fill('boolean').join(',')+']'),/512/);
  const r=inspect('readonly [amount:number, enabled?:boolean]');
  assert.equal(r.finite,false);
  assert.deepEqual(r.sampledFields,['event.data[0]']);
  assert.equal(r.events.length,9);
});
