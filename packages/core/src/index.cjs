'use strict';
// @stateprove/core — Layer 2 generic transition system formal verification engine.
// Zero dependency on V53 or .dpp; depends only on @stateprove/smt.

const encoderMod = require('./smt-encoder.cjs');
const bmcMod = require('./bmc-and-runners.cjs');
const replayMod = require('./replay.cjs');
const boundsMod = require('./bounds-analysis.cjs');
const orchMod = require('./orchestrator.cjs');
const stepperMod = require('./ir-stepper.cjs');
const portfolioMod = require('./worker-portfolio.cjs');
const leanMod = require('./lean-export.cjs');
const graphCertMod = require('./graph-certificate.cjs');
const leanNodeSplitMod = require('./lean-node-split.cjs');
const ic3Mod = require('./ic3ia.cjs');
const concreteSearchMod = require('./concrete-search.cjs');
const concreteLassoMod = require('./concrete-lasso.cjs');
const proveRunMachine = require('./prove-run-machine.cjs');

const proveParallelIC3 = require('./parallel-ic3.cjs').createParallelIC3(encoderMod.encoder, ic3Mod.ic3prove);

module.exports = {
  ...require('./verdict.cjs'),
  ...require('./parallel-certificate.cjs'),
  // Primary verification API
  ...require('./proof-engine.cjs'),
  ...require('./parallel-proof.cjs'),
  proveParallelCounters: require('./parallel-counters.cjs').createCounters(encoderMod.encoder, ic3Mod.ic3prove),
  proveParallelIC3,
  proveParallelAuto: require('./parallel-policy.cjs')(proveParallelIC3),
  snapshotKey: require('./parallel-guarded.cjs').snapshotKey, proveGuarded: require('./parallel-guarded.cjs').createGuarded(proveParallelIC3),
  proveCore: orchMod.proveCore,
  proveOwn: orchMod.proveOwn,
  quickConcrete: orchMod.quickConcrete,
  quickBmc: require('./worker-portfolio.cjs').quickBmc,
  PROPERTY_KINDS_PROVED: orchMod.PROPERTY_KINDS_PROVED,
  RESPONSE_CODES: orchMod.RESPONSE_CODES,
  EXPRESSIONS: orchMod.EXPRESSIONS,

  // Encoder & SMT/CHC export
  encoder: encoderMod.encoder,
  horn: bmcMod.horn,
  unroll: bmcMod.unroll,
  unrollSmt2: bmcMod.unrollSmt2,
  incUnroll: bmcMod.incUnroll,
  ownRun: bmcMod.ownRun,
  z3run: bmcMod.z3run,
  z3version: bmcMod.z3version,
  Unsupported: encoderMod.Unsupported,
  sourceMatches: encoderMod.sourceMatches,

  // Replay & generic IR StepEngine
  replay: replayMod.replay,
  integerEvidenceIR: require("./ir-integers.cjs").integerEvidenceIR,
  IRStepEngine: stepperMod.IRStepEngine,
  createIRStepEngineFactory: stepperMod.createIRStepEngineFactory,

  // Bounds & overflow analysis
  evaluationBound: boundsMod.evaluationBound,
  bigW: boundsMod.bigW,
  partsAtEveryBoundary: boundsMod.partsAtEveryBoundary,
  guardBoundsOf: boundsMod.guardBoundsOf,
  staticExprsInSafe: boundsMod.staticExprsInSafe,

  // IC3ia & concrete search
  ic3prove: ic3Mod.ic3prove,
  withSearch: ic3Mod.withSearch,
  setSearch: ic3Mod.setSearch,
  searchNow: ic3Mod.searchNow,
  concreteSearch: concreteSearchMod,
  concreteLasso: concreteLassoMod,

  // Portfolio & Lean export & ProveRun machine
  choosePortfolioStrategy: portfolioMod.choosePortfolioStrategy,
  createBlobWorkerUrl: portfolioMod.createBlobWorkerUrl,
  emitLeanCertificate: leanMod.emitLeanCertificate,
  graphCertificate: graphCertMod,
  leanNodeSplit: leanNodeSplitMod,
  proveRunMachine,
};
