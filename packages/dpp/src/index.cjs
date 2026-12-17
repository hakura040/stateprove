'use strict';
// @stateprove/dpp — Layer 3 DPP parser, V53 execution core (no codegen), and Stateprove integration.
const core = require('@stateprove/core');
const V53 = require('./v53-engine.cjs');
const { compileDpp, modelOf, propertyAst, buildDiagramLayout } = require('./dpp-adapter.cjs');
const { V53StepEngine, createV53StepEngineFactory } = require('./v53-step-engine.cjs');
const { dppToMermaid, mermaidToDpp, dppToXState, dppToSvg, generateVitestFromReplay } = require('./bridges.cjs');
const { scxmlToDpp } = require('./scxml-bridge.cjs');
const { formatDpp } = require('./formatter.cjs');
const { diagnoseDpp, fixDpp, didYouMean, suggestCliFlag } = require('./dpp-fix.cjs');

function proveDpp(source, opts = {}) {
  const M = modelOf(source, opts);
  const factory = createV53StepEngineFactory(source, opts);
  return core.prove(M, factory, opts.proofEngine ? opts : { ...opts, quickConcrete: opts.quickConcrete ?? 'auto' });
}

async function proveDppAsync(source, opts = {}) {
  const M = modelOf(source, opts);
  const factory = createV53StepEngineFactory(source, opts);
  return core.proveAsync(M, factory, opts.proofEngine ? opts : { ...opts, quickConcrete: opts.quickConcrete ?? 'auto' });
}

function proveDppProperty(source, prop, opts = {}) {
  const M = modelOf(source, opts);
  const factory = createV53StepEngineFactory(source, opts);
  return core.proveProperty(M, factory, prop, opts);
}

function exportDppChc(source, opts = {}) {
  const M = modelOf(source, opts);
  const E = core.encoder(M, { math: true });
  return core.horn(E);
}

function exportDppSmt2(source, { depth = 10, ...opts } = {}) {
  const M = modelOf(source, opts);
  const E = core.encoder(M, { math: true });
  return core.unrollSmt2(E, depth);
}

module.exports = {
  proveDpp,
  proveDppAsync,
  proveDppProperty,
  exportDppChc,
  exportDppSmt2,
  compileDpp,
  modelOf,
  propertyAst,
  buildDiagramLayout,
  V53StepEngine,
  createV53StepEngineFactory,
  dppToMermaid,
  mermaidToDpp,
  dppToXState,
  dppToSvg,
  scxmlToDpp,
  formatDpp,
  diagnoseDpp,
  fixDpp,
  didYouMean,
  suggestCliFlag,
  generateVitestFromReplay,
  SAMPLES: V53.V53_SAMPLES,
  V53,
};
