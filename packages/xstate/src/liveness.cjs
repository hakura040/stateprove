'use strict';

// A single outstanding obligation represents the oldest unsatisfied trigger.
function monitor(property, snapshot, parent, action) {
  if (!property) return null;
  const active = parent?.age != null || (property.from ? snapshot.matches(property.from) : !parent);
  if (!active) return null;
  const age = property.withinMs == null ? 0 :
    (parent?.age != null ? parent.age + (action.advanceMs || 0) : 0);
  if (age > property.withinMs) return age;
  return snapshot.matches(property.to) ? null : age;
}

// Iterative Kosaraju on the subgraph where a response remains outstanding.
function fairCycle(nodes, fair, pathTo, deadline, strong = []) {
  const allowed = new Set(nodes);
  const finished = [];
  const seen = new Set();
  const check = () => { if (Date.now() >= deadline) throw new Error('Liveness time limit'); };
  for (const start of nodes) {
    if (start.age == null || seen.has(start)) continue;
    const stack = [[start, 0]];
    seen.add(start);
    while (stack.length) {
      check();
      const frame = stack.at(-1);
      const edge = frame[0].edges[frame[1]++];
      if (!edge) finished.push(stack.pop()[0]);
      else if (allowed.has(edge.to) && edge.to.age != null && !seen.has(edge.to)) {
        stack.push([edge.to, 0]);
        seen.add(edge.to);
      }
    }
  }
  while (finished.length) {
    const start = finished.pop();
    if (!seen.delete(start)) continue;
    const component = new Set([start]);
    for (const node of component) {
      check();
      for (const p of node.predecessors) if (seen.delete(p)) component.add(p);
    }
    const inside = edge => component.has(edge.to);
    if (!start.edges.some(inside)) continue;
    // A fair closed walk visits a disabling state or takes the required
    // transition for each label. Include exits when testing enabledness.
    const required = [];
    for (const label of fair) {
      let witness;
      for (const node of component) {
        check();
        const matches = e => (e.action.advanceMs ? '$time' : e.action.event?.type) === label;
        const edge = node.edges.find(e => inside(e) && matches(e));
        if (edge || !node.edges.some(matches)) { witness = { node, edge }; break; }
      }
      if (!witness) break;
      required.push(witness);
    }
    if (required.length !== fair.length) continue;
    // Strong fairness: if a label is enabled anywhere but can only leave
    // this SCC, a fair subcycle must avoid all states enabling that label.
    let prune = false;
    for (const label of strong) {
      const matches = e => (e.action.advanceMs ? '$time' : e.action.event?.type) === label;
      const active = [];
      let witness;
      for (const node of component) {
        check();
        const edge = node.edges.find(e => inside(e) && matches(e));
        if (edge) { witness = { node, edge }; break; }
        if (node.edges.some(matches)) active.push(node);
      }
      if (witness) required.push(witness);
      else if (active.length) {
        const skip = new Set(active);
        const sub = fairCycle([...component].filter(n => !skip.has(n)), fair, pathTo, deadline, strong);
        if (sub) return sub;
        prune = true;
        break;
      }
    }
    if (prune) continue;
    const trace = pathTo(start);
    const cycleStart = trace.length - 1;
    let current = start;
    function take(edge) {
      current = edge.to;
      const { value, context, status, output } = current.snapshot;
      trace.push({ ...edge.action, value, context, status, output });
    }
    function walk(goal) {
      const prev = new Map([[current, null]]);
      for (const [node] of prev) {
        check();
        if (node === goal) break;
        for (const edge of node.edges) {
          if (inside(edge) && !prev.has(edge.to)) prev.set(edge.to, { node, edge });
        }
      }
      const route = [];
      for (let p = prev.get(goal); p; p = prev.get(p.node)) route.push(p.edge);
      route.reverse().forEach(take);
    }
    take(start.edges.find(inside));
    for (const { node, edge } of required) {
      walk(node);
      if (edge) take(edge);
    }
    walk(start);
    return { trace, cycleStart };
  }
}
module.exports = { monitor, fairCycle };
