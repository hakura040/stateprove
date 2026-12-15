'use strict';

// Configuration symbols stay fixed for the lifetime of one IC3ia instance.
function stateSymbols(E, before, after) {
  const inputs = new Set(E.inputs.map(v => v.name));
  const names = new Set();
  for (const k of E.keys) if (!inputs.has(k)) {
    names.add(before[k]);
    names.add(after[k]);
  }
  return names;
}

// Keep the order and identity of each frame. The 32-bit signature is
// only a negative filter. Exact subset checks resolve all collisions.
function signature(clause) {
  let bits = 0;
  for (const literal of clause) bits |= 1 << (literal & 31);
  return bits;
}
function subsume(frames, level, clause, cache) {
  const mask = signature(clause);
  for (let j = 1; j <= level && j < frames.length; j++) {
    const frame = frames[j];
    let write = 0;
    for (let read = 0; read < frame.length; read++) {
      const other = frame[read];
      if (other !== clause && other.length >= clause.length) {
        let bits = cache.get(other);
        if (bits === undefined) {
          bits = signature(other);
          cache.set(other, bits);
        }
        if ((bits & mask) === mask && clause.every(l => other.includes(l))) continue;
      }
      if (write !== read) frame[write] = other;
      write++;
    }
    if (write !== frame.length) frame.length = write;
  }
}
module.exports = { stateSymbols, subsume };
