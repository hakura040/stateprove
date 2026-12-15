'use strict';

// Replace the first DFS cycle with a shorter reachable closed walk.
// Prefixes already come from BFS. Stop at budget without losing the witness.
function shortestCycle(nodes, original, pathTo, budget, deadline) {
  let best = original;
  let attempts = 0;
  for (const start of nodes) {
    if (!start.outDegree) continue;
    if (attempts >= budget || Date.now() >= deadline) break;
    const prefix = pathTo(start);
    if (prefix.length + 1 >= best.trace.length) break;
    const queue = [{ node: start, depth: 0 }];
    const prev = new Map([[start, null]]);
    for (const { node, depth } of queue) {
      if (prefix.length + depth + 1 >= best.trace.length) break;
      let closed = false;
      for (const edge of node.edges) {
        if (++attempts > budget || Date.now() >= deadline) return best;
        if (edge.to === start) {
          const walk = [edge];
          for (let p = prev.get(node); p; p = prev.get(p.node)) walk.push(p.edge);
          const trace = [...prefix];
          for (const e of walk.reverse()) {
            const { value, context, status, output } = e.to.snapshot;
            trace.push({ ...e.action, value, context, status, output });
          }
          best = { trace, cycleStart: prefix.length - 1 };
          closed = true;
          break;
        }
        if (edge.to.outDegree && !prev.has(edge.to)) {
          prev.set(edge.to, { node, edge });
          queue.push({ node: edge.to, depth: depth + 1 });
        }
      }
      if (closed) break;
    }
  }
  return best;
}

function differences(before, after, path, changes) {
  if (Object.is(before, after)) return;
  if (before && after && typeof before === 'object' && typeof after === 'object' &&
      Array.isArray(before) === Array.isArray(after)) {
    for (const k of new Set([...Object.keys(before), ...Object.keys(after)])) {
      differences(Object.hasOwn(before,k) ? before[k] : undefined,
        Object.hasOwn(after,k) ? after[k] : undefined, [...path,k], changes);
    }
  } else changes.push({ path, before, after });
}

function explainTrace(result) {
  const steps = [];
  let elapsedMs = 0;
  for (const [i, step] of result.trace.entries()) {
    elapsedMs += step.advanceMs || 0;
    if (!i) continue;
    const prev = result.trace[i - 1];
    const changes = [];
    differences(prev.context, step.context, [], changes);
    steps.push({ index: i, elapsedMs, trigger: step.event?.type || step.fired?.join(',') || '$time',
      from: prev.value, to: step.value, changes });
  }
  return { code: result.code, elapsedMs, cycleStart: result.cycleStart,
    lastTransition: steps.at(-1), steps };
}

module.exports = { shortestCycle, explainTrace };
