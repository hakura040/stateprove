'use strict';
// The XState stabilization loop runs synchronously inside a single transition.
// Set its own guard on a private machine so another caller keeps its settings.
function boundedMachine(machine, maxMicrosteps = 1000) {
  if (!Number.isSafeInteger(maxMicrosteps) || maxMicrosteps < 1) {
    throw new RangeError('maxMicrosteps must be a positive safe integer');
  }
  if (typeof machine.options?.maxIterations !== 'number') {
    throw new Error('Exploration requires XState with maxIterations support (tested with 5.33.5)');
  }
  const copy = machine.provide({});
  if (!copy.options || copy.options === machine.options) {
    throw new Error('XState machine options cannot be isolated');
  }
  copy.options.maxIterations = Math.min(machine.options.maxIterations, maxMicrosteps);
  return copy;
}

function historyOf(snapshot) {
  return Object.fromEntries(Object.entries(snapshot.historyValue || {}).map(
    ([id, nodes]) => [id, nodes.map(node => node.id)]
  ));
}

module.exports = { boundedMachine, historyOf };
