'use strict';

// All cases are plain data: failures can be moved between machines without
// serializing functions. The XState constructors are supplied per version.
function generate(seed) {
  let x = seed >>> 0;
  const pick = n => {
    x = (Math.imul(1664525, x) + 1013904223) >>> 0;
    return (x >>> 8) % n;
  };
  const family = ['guard', 'parallel', 'timer', 'actor'][seed % 4];
  const events = Array.from({ length: 3 }, (_, i) => ({ type: 'E' + i, amount: 1 + pick(7) }));
  const edges = Array.from({ length: 3 }, () => events.map(() => ({
    threshold: pick(8), yes: pick(3), no: pick(3),
  })));
  return { family, events: family === 'timer' ? [] : events, edges,
    delays: [1 + pick(6), 1 + pick(6), 1 + pick(6)], initial: pick(3) };
}

function build(spec, xs) {
  const { events, edges, initial, family, delays } = spec;
  const name = n => 's' + n;
  const graph = offset => ({
    initial: name((initial + offset) % 3),
    states: Object.fromEntries(edges.map((row, i) => [name(i), {
      on: Object.fromEntries(events.map(({ type }, j) => {
        const edge = row[(j + offset) % row.length];
        return [type, [
          { guard: ({ event }) => event.amount >= edge.threshold, target: name(edge.yes) },
          { target: name(edge.no) },
        ]];
      })),
    }])),
  });
  if (family === 'guard') return xs.createMachine(graph(0));
  if (family === 'parallel') return xs.createMachine({ type: 'parallel', states: {
    left: graph(0), right: graph(1),
  } });
  if (family === 'timer') {
    const region = i => ({ initial: 'start', states: {
      start: { after: { [delays[i]]: { target: 'end', actions: xs.assign({
        n: ({ context }) => context.n * 10 + edges[i][0].threshold + 1,
      }) } } }, end: {},
    } });
    return xs.createMachine({ context: { n: initial }, type: 'parallel',
      states: { a: region(0), b: region(1), c: region(2) } });
  }
  const child = graph(0);
  for (const [id, state] of Object.entries(child.states)) {
    state.entry = xs.sendParent({ type: 'ACK', id });
  }
  const on = Object.fromEntries(events.map(event => [event.type, {
    actions: xs.sendTo('job', event),
  }]));
  on.ACK = { actions: xs.assign({ reply: ({ event }) => event.id }) };
  return xs.createMachine({ context: { reply: '' }, on,
    invoke: { id: 'job', src: xs.createMachine(child) } });
}

module.exports = { generate, build };
