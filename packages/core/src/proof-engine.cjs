'use strict';

// A provider owns its solver, encoder and certificate checker as a unit.
const orchestrator = require('./orchestrator.cjs');
const PROOF_API_VERSION = 1;
const IR_VERSION = 1;
const builtinProofEngine = Object.freeze({
  apiVersion: PROOF_API_VERSION,
  irVersion: IR_VERSION,
  id: 'stateprove',
  prove: orchestrator.prove,
  proveAsync: orchestrator.proveAsync,
  proveProperty: orchestrator.proveProperty,
});

function contractError(message) {
  return Object.assign(new TypeError(message), { code: 'INCOMPATIBLE_PROOF_ENGINE' });
}

function select(options, method) {
  const { proofEngine = builtinProofEngine, ...rest } = options;
  if (!proofEngine || proofEngine.apiVersion !== PROOF_API_VERSION ||
      proofEngine.irVersion !== IR_VERSION || typeof proofEngine.id !== 'string' ||
      !proofEngine.id.trim() || typeof proofEngine[method] !== 'function') {
    throw contractError('Expected proof API v1, IR v1, engine id and ' + method);
  }
  return { engine: proofEngine, rest };
}

const verdicts = new Set([
  'PROVED', 'PROVED_EXACT_REALS', 'FAILS', 'UNKNOWN', 'NOT_SUPPORTED',
  'NOT_CERTIFIED', 'NOT_CONFIRMED', 'FAILS_BEYOND_DEPTH',
]);

function checked(engine, model, result, property) {
  if (engine === builtinProofEngine) return result;
  if (!result || typeof result.then === 'function' ||
      !(verdicts.has(result.result) || (property && result.result === 'VACUOUS'))) {
    throw contractError(engine.id + ' returned an invalid verdict');
  }
  if (property) {
    if (result.property !== property.id) throw contractError('Property id mismatch');
  } else {
    if (result.model !== model.name) throw contractError('Model name mismatch');
    if (result.result === 'FAILS' && !result.replay?.length) {
      throw contractError('Missing counterexample replay');
    }
    if (result.replay !== undefined && !Array.isArray(result.replay)) {
      throw contractError('Invalid counterexample replay');
    }
  }
  return result;
}

function prove(model, factory, options = {}) {
  const { engine, rest } = select(options, 'prove');
  return checked(engine, model, engine.prove(model, factory, rest));
}

async function proveAsync(model, factory, options = {}) {
  const { engine, rest } = select(options, 'proveAsync');
  return checked(engine, model, await engine.proveAsync(model, factory, rest));
}

function proveProperty(model, factory, property, options = {}) {
  const { engine, rest } = select(options, 'proveProperty');
  return checked(engine, model, engine.proveProperty(model, factory, property, rest), property);
}

module.exports = { PROOF_API_VERSION, IR_VERSION, builtinProofEngine, prove, proveAsync, proveProperty };
