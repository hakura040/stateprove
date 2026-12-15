'use strict';

// An explicit finite register is a participant in the events it reads
// or writes. Each contract relates ONE local state to a joint register valuation.
// The join forgets correlations between locals, so only exclusion is proof.
function contracts(models, machines, labels, bad, registers, limit) {
  const components = models.map((_, i) => i).filter(i => !registers.includes(i));
  const facts = new Map();
  const dirty = new Set();
  const stats = { pairs:0, passes:0, blocked:0, status:'inconclusive' };
  function insert(value, i, state) {
    if (!facts.has(value)) facts.set(value, new Map());
    const row = facts.get(value);
    if (!row.has(i)) row.set(i, new Set());
    const set = row.get(i);
    if (set.has(state)) return true;
    if (stats.pairs >= limit) return false;
    stats.pairs++;
    set.add(state);
    dirty.add(value);
    return true;
  }
  for (const i of components) {
    if (!insert(JSON.stringify(registers.map(j => machines[j].initial)), i, machines[i].initial)) return { ...stats, status:'limit' };
  }
  while (dirty.size) {
    const value = dirty.values().next().value;
    dirty.delete(value);
    stats.passes++;
    const row = facts.get(value);
    for (const event of labels.keys()) {
      const before = JSON.parse(value);
      const after = registers.map((j,k) => {
        const update = models[j].edges.get(event);
        return update ? update.get(before[k]) : before[k];
      });
      if (after.includes(undefined)) continue;
      const next = JSON.stringify(after);
      // A participant guarantees that the event cannot happen if no
      // reachable local state at this value can accept it. Other
      // components may then assume this environment step is absent.
      const post = new Map();
      for (const i of components) {
        const edge = models[i].edges.get(event);
        const targets = new Set();
        for (const s of row.get(i)) {
          if (!edge) targets.add(s);
          else if (edge.has(s)) targets.add(edge.get(s));
        }
        if (!targets.size) break;
        post.set(i, targets);
      }
      if (post.size !== components.length) { stats.blocked++; continue; }
      for (const [i, targets] of post) for (const s of targets) {
        if (!insert(next, i, s)) return { ...stats, status:'limit' };
      }
    }
  }
  // Emit the inductive relation only after closure. Each clause means
  // registers == value implies local[i] belongs to allowed[i].
  const lemmas = [];
  for (const [value, row] of facts) {
    const registersAt = JSON.parse(value);
    for (const pattern of bad) {
      if (pattern.every(([i,s]) => row.has(i) ? row.get(i).has(s) :
          registersAt[registers.indexOf(i)] === s)) return stats;
    }
    lemmas.push({
      when:Object.fromEntries(registers.map((i,k)=>[machines[i].id,registersAt[k]])),
      allowed:Object.fromEntries([...row].map(([i,set])=>[machines[i].id,[...set]]))
    });
  }
  return { ...stats, status:'excluded', lemmas };
}
module.exports = { contracts };
