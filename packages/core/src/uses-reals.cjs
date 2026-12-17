'use strict';

// usesReals also checks literals in the IR. A model can
// perform binary64 arithmetic without declaring a single real variable.
module.exports = function usesReals(model) {
  if (model.values.some(v => v.type === 'real') ||
      model.events.some(e => e.parameters.some(p => p.type === 'real'))) return true;
  const stack = [model.states, model.transitions, ...model.values.map(v => v.initial)];
  const seen = new Set();
  while (stack.length) {
    const node = stack.pop();
    if (!node || typeof node !== 'object' || seen.has(node)) continue;
    if (node.kind === 'Literal' && node.literalType === 'real') return true;
    seen.add(node);
    for (const item of Object.values(node)) if (item && typeof item === 'object') stack.push(item);
  }
  return false;
};
