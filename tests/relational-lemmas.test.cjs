'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const dpp = require('@stateprove/dpp');
const pipeline = require('../benchmarks/lemma-study/relations/difference.cjs');
const race = `language dpp 1.0;
model DeadlineRace {
  const SHORT: duration = 2s;
  const LONG: duration = 3s;
  event RESET;
  initial Waiting;
  state Waiting {
    timer first;
    timer last;
    entry { start Waiting.first for SHORT; start Waiting.last for LONG; }
    exit { cancel Waiting.first; cancel Waiting.last; }
  }
  state Done {}
  state Bad { invariant false; }
  transition T1 from Waiting on timeout(Waiting.first) external to Done priority normal {}
  transition T2 from Waiting on timeout(Waiting.last) external to Bad priority normal {}
  transition Again from Done on RESET external to Waiting priority normal {}
}
`;

function checked(source, skipOverflow=false) {
  const r = dpp.proveDpp(source,{timeoutMs:12000,skipOverflow});
  assert.equal(r.result,'PROVED');
  for (const key of ['init','step','safe']) assert.equal(r.certificate[key],true);
  if (!skipOverflow) assert.equal(r.overflow.result,'NONE');
  return r.modelLemmas;
}

function fails(source) {
  const r = dpp.proveDpp(source,{timeoutMs:10000,quickConcrete:false});
  assert.equal(r.result,'FAILS');
  assert.equal(r.code,'INVARIANT_FALSE');
  assert.equal(r.replay.at(-1).code,r.code);
}

test('paired counters retain a different checked offset at each leaf',()=>{
  const lemmas = checked(pipeline(3),true);
  assert.deepEqual(lemmas.filter(l=>l.kind==='D4').map(l=>l.from).sort(),['S0','S1','S2','S3']);
});

test('a conflicting update cannot justify a constant offset',()=>{
  fails(pipeline(3,true));
});

test('named timer durations and literals give the same checked ordering',()=>{
  const orders = source => checked(source).filter(l=>l.kind==='E2').map(l=>l.lemma);
  const named = orders(race);
  assert.equal(named.length,1);
  assert.deepEqual(named,orders(race.replace('for SHORT','for 2s').replace('for LONG','for 3s')));
});

test('restarting one timer invalidates its initial ordering',()=>{
  const changed = race.replace('event RESET;', 'event RESET; event DELAY;')
    .replace('  transition Again', '  transition Delay from Waiting on DELAY internal priority normal { action { cancel Waiting.first; start Waiting.first for 4s; } }\n  transition Again');
  fails(changed);
  fails(race.replace('2s','4s'));
});
