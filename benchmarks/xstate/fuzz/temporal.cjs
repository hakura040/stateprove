'use strict';
const { createMachine } = require('xstate');
const { exploreXState } = require('@stateprove/xstate');

// Independent oracle: simple prefixes up to the first repeat, and exhaustive
// enumeration of recurrent vertex sets. No production graph routines.
function check(seed) {
  let x = seed;
  function draw() {
    x = (Math.imul(1664525, x) + 1013904223) >>> 0;
    return (x >>> 10) % 5;
  }
  const vertices = [0,1,2,3];
  const graph = vertices.map(() => [draw(),draw(),draw()]);
  const labels = ['A','B','C'];
  const states = Object.fromEntries(vertices.map(i => ['s'+i, {
    on: Object.fromEntries(graph[i].flatMap((to,k) => to === 4 ? [] : [[labels[k],'s'+to]])),
  }]));
  const m = createMachine({ initial: 's0', states });
  const events = labels.map(type => ({ type }));
  const outgoing = i => graph[i].filter(j => j !== 4);
  function reachable(start, allowed = vertices) {
    const visited = new Set([start]);
    for (const i of visited) for (const j of outgoing(i)) if (allowed.includes(j)) visited.add(j);
    return [...visited];
  }
  const paths = [];
  function enumerate(path) {
    const at = path.at(-1);
    if (!outgoing(at).length) return paths.push([...path, at]);
    for (const to of outgoing(at)) {
      if (path.includes(to)) paths.push([...path,to]);
      else enumerate([...path,to]);
    }
  }
  enumerate([0]);
  const hit = p => p.includes(3);
  const until = p => hit(p) && !p.slice(0,p.indexOf(3)).includes(2);
  const all = reachable(0);
  const bad = reachable(0,[0,1,2]);
  function recurrent(allowed, strong, fair) {
    for (let mask = 1; mask < 16; mask++) {
      const group = allowed.filter(i => mask & (1 << i));
      if (!group.length || group.some(i => reachable(i,group).length !== group.length)) continue;
      if (!group.some(i => outgoing(i).some(j => group.includes(j)))) continue;
      if (fair.every(k => !group[strong ? 'some' : 'every'](i => graph[i][k] !== 4) ||
          group.some(i => group.includes(graph[i][k])))) return true;
    }
    return false;
  }
  const expected = {
    AX: paths.every(p => p[1] === 3), EX: paths.some(p => p[1] === 3),
    AF: paths.every(hit), EF: paths.some(hit), AG: !paths.some(hit), EG: !paths.every(hit),
    AU: paths.every(until), EU: paths.some(until), recover: all.every(i => reachable(i).includes(3)),
    GF: !all.some(i => i !== 3 && !outgoing(i).length) && !recurrent(all.filter(i => i !== 3), false, []),
  };
  Object.assign(expected, { X: expected.AX, U: expected.AU, G: expected.AG, F: expected.AF });
  const avoid = { not: 's3' };
  const pair = [{ not: 's2' },'s3'];
  const properties = { AX:{AX:'s3'}, EX:{EX:'s3'}, AF:{AF:'s3'}, EF:{EF:'s3'}, AG:{AG:avoid},
    EG:{EG:avoid}, AU:{AU:pair}, EU:{EU:pair}, recover:{AG:{EF:'s3'}}, GF:{GF:'s3'},
    X:{X:'s3'}, U:{U:pair}, G:{G:avoid}, F:{F:'s3'} };
  const result = exploreXState(m, { events, properties });
  function compare(op, want, got) {
    if (want !== got) throw new Error(JSON.stringify({ seed, graph, op, want, got }));
  }
  for (const [op,want] of Object.entries(expected)) {
    compare(op, want ? 'HOLDS' : 'FAILS', result.checks?.[op]?.result);
  }
  for (const strong of [false,true]) {
    const op = strong ? 'strongFairness' : 'weakFairness';
    const failure = bad.some(i => !outgoing(i).length) || recurrent(bad,strong,[0,1]);
    const r = exploreXState(m, { events, liveness: { to: 's3', [op]: ['A','B'] }, replayOnActor: true });
    compare(op, failure ? 'FAILS' : 'EXHAUSTED', r.result);
  }
  return Object.keys(expected).length + 2;
}
if (require.main === module) {
  const count = Number(process.argv[2] ?? 10000);
  const first = Number(process.argv[3] ?? 0);
  if (!Number.isSafeInteger(count) || count < 1 || !Number.isSafeInteger(first) ||
      first < 0 || first + count > 2 ** 32) throw new Error('Invalid seed range');
  let comparisons = 0;
  for (let seed = first; seed < first + count; seed++) comparisons += check(seed);
  console.log(JSON.stringify({ first, count, comparisons, mismatches: 0 }));
}
module.exports = { check };
