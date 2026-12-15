'use strict';
const { exploreXState, exploreAsync } = require('@stateprove/xstate');
const { loadTypedMachine } = require('./typed-machine.cjs');

function verifyTyped(file, options) {
  const inferred = {};
  const machine = loadTypedMachine(file, undefined, inferred);
  const reached = new Set();
  const ranges = new Map();
  const declared = [];
  function visit(node) {
    if (node.type === 'history') return;
    if (node !== machine.root) declared.push(node.id);
    Object.values(node.states).forEach(visit);
  }
  visit(machine.root);
  const explore = declaredAsync(machine.root) ? exploreAsync : exploreXState;
  const result = explore(machine, {
    ...options, events: inferred.events, checkDeadlock: true, replayOnActor: true,
    invariant(snapshot) {
      for (const [key, n] of Object.entries(snapshot.context)) {
        if (!Number.isSafeInteger(n)) continue;
        const r = ranges.get(key) || { min: n, max: n };
        ranges.set(key, { min: Math.min(n, r.min), max: Math.max(n, r.max) });
      }
      for (const n of snapshot._nodes) reached.add(n.id);
      return options.invariant ? options.invariant(snapshot) : true;
    },
  });
  if (inferred.finite && result.coverage.exhaustive) inferred.unreached = declared.filter(id => !reached.has(id));
  inferred.observedRanges = Object.fromEntries(ranges);
  result.inferred = inferred;
  result.scope={kind:'v5',property:options.invariant ? require('./scope.cjs').digest(options.propertySource ?? String(options.invariant)) : null};
  if (!options.invariant && result.coverage?.properties) {
    result.coverage.properties=result.coverage.properties.filter(p=>p!=='invariant');
  }
  if (!inferred.finite) {
    result.coverage.assumptions.push('sampled-event-fields');
    // Exhausting a sampled alphabet is not a proof of unreachability.
    for (const node of result.coverage.report?.nodes || []) {
      if (node.status === 'unreached') node.status = 'unobserved';
    }
    for (const warning of result.warnings || []) {
      if (['UNREACHABLE_BRANCH','NEVER_ENABLED_GUARD','SHADOWED_TRANSITION','UNREACHABLE_TRIGGER',
        'VACUOUS_PROPERTY'].includes(warning.code)) {
        warning.sampledCode = warning.code;
        warning.code = 'UNOBSERVED_IN_SAMPLE';
      }
    }
    if (result.result === 'EXHAUSTED' || result.code === 'DEADLOCK') {
      result.sampledCode = result.code;
      result.result = 'UNKNOWN';
      result.code = result.coverage.inconclusiveReason = 'SAMPLED_EVENT_DOMAIN';
      result.coverage.exhaustive = false;
    }
  }
  return result;
}

// Discover direct machine definitions only. Do not execute arbitrary helper
// modules just to learn whether they export a machine.
function inspectDirectory(dir) {
  const ts = require('typescript');
  const path = require('node:path');
  const files = ts.sys.readDirectory(dir, ['.ts','.mts'], ['**/node_modules/**','**/dist/**','**/.git/**']);
  const skipped = [];
  const candidates = [], attention = [];
  for (const file of files.sort()) {
    const name = path.relative(dir, file).replace(/\\/g, '/');
    const source = ts.createSourceFile(file, ts.sys.readFile(file) || '', ts.ScriptTarget.Latest, true);
    let machine = false;
    function visit(node) {
      if (ts.isCallExpression(node) && /(^|\.)(createMachine|provide)$/.test(node.expression.getText())) machine = true;
      ts.forEachChild(node, visit);
    }
    visit(source);
    if (source.isDeclarationFile || !machine || !source.statements.some(ts.isExportAssignment)) {
      if (machine && !source.isDeclarationFile) attention.push({file:name, reason:'NO_DEFAULT_EXPORT'});
      skipped.push(name);
      continue;
    }
    candidates.push(name);
  }
  return { candidates, attention, skipped };
}

function verifyDirectory(dir, options) {
  const path = require('node:path');
  const {candidates,skipped,attention} = inspectDirectory(dir);
  const reports = [];
  for (const name of candidates) {
    const file = path.join(dir,name);
    try { reports.push({ file: name, ...verifyTyped(file, options) }); }
    catch (error) { reports.push({ file: name, result: 'UNKNOWN', code: 'PROJECT_ERROR', message: error.message }); }
  }
  const result = reports.some(r => r.result === 'FAILS') ? 'FAILS' :
    !reports.length || (options.strictCi && attention.length) || reports.some(r => r.result !== 'EXHAUSTED') ? 'UNKNOWN' : 'EXHAUSTED';
  return { result, code: !reports.length ? 'NO_MACHINES' : options.strictCi && attention.length ? 'UNCHECKED_MACHINES' : 'PROJECT_CHECK', reports, skipped, attention,
    states: reports.reduce((s,r) => s + (r.states || 0),0),
    transitions: reports.reduce((s,r) => s + (r.transitions || 0),0),
    coverage: { scope: 'discovered-default-exports', files: reports.length, skipped } };
}
module.exports = { verifyTyped, verifyDirectory, inspectDirectory };

function declaredAsync(node) {
  return !!(node.config.invoke || node.config.after || Object.values(node.states).some(declaredAsync));
}
