'use strict';
// V53StepEngine — implements @stateprove/core's StepEngine / StepEngineFactory
// encapsulating V53Engine internals (E.committed, fast snapshot/restore, etc.).
const V53 = require('./v53-engine.cjs');
const { compileDpp, propertyAst } = require('./dpp-adapter.cjs');

function unwrapVal(x) {
  return x && typeof x === 'object' && 'value' in x ? x.value : x;
}

function formatSnapshot(committed) {
  const variables = {};
  for (const [k, v] of committed.variables) variables[k] = unwrapVal(v);
  const inputs = {};
  for (const [k, v] of committed.inputs) inputs[k] = unwrapVal(v);
  const timers = {};
  for (const [k, t] of committed.timers) {
    timers[k] = {
      running: !!t.running,
      remaining: t.running ? t.deadline - committed.logicalTime : 0,
      deadline: t.deadline,
    };
  }
  const snap = {
    leafState: committed.leafState,
    state: committed.leafState,
    logicalTime: committed.logicalTime,
    variables,
    values: variables,
    inputs,
    timers,
  };
  Object.defineProperty(snap, '_v53Committed', { value: committed, enumerable: false });
  return snap;
}

function formatResult(r) {
  const fired = [];
  if (Array.isArray(r.trace)) {
    for (const x of r.trace) {
      if (x.transitionId) fired.push(x.transitionId);
      else if (x.transition) fired.push(x.transition);
    }
  }
  return {
    ok: !!r.ok,
    rejected: !!r.rejected,
    code: r.code,
    message: r.diagnostic && r.diagnostic.message ? r.diagnostic.message : r.message,
    diagnostic: r.diagnostic,
    state: r.state || (r.snapshot && r.snapshot.leafState),
    fired,
    trace: r.trace || [],
  };
}

class V53StepEngine {
  constructor(compilation, { fast = false } = {}) {
    if (fast) {
      this.engine = new V53.V53Engine(compilation, {
        semanticDigest: (w) => w.leafState + '|' + w.logicalTime,
      });
      this.engine.committedDigest = () => '';
      this.engine.recordOperation = (_o, _b, r) => r;
      this.engine.freezeSnapshot = (w, h) => Object.freeze({ ...w, historyCursor: h });
    } else {
      this.engine = new V53.V53Engine(compilation);
    }
  }

  start(initialInputs = {}) {
    return formatResult(this.engine.start(initialInputs || {}));
  }

  dispatch(event, args = {}) {
    return formatResult(this.engine.dispatch(event, args || {}));
  }

  setInputs(patch = {}) {
    return formatResult(this.engine.setInputs(patch || {}));
  }

  advance(duration) {
    return formatResult(this.engine.advance(duration));
  }

  snapshot() {
    // before start there is no state (before: a TypeError on committed.variables of null)
    if (!this.engine.committed) throw Object.assign(new Error('NOT_STARTED: snapshot() before start()'), { code: 'NOT_STARTED' });
    return formatSnapshot(this.engine.committed);
  }

  restore(snap) {
    if (snap && snap._v53Committed) {
      this.engine.committed = snap._v53Committed;
      this.engine.history = [snap._v53Committed];
      this.engine.historyCursor = 0;
      this.engine.control = 'Idle';
      return;
    }
    throw new Error('V53StepEngine.restore requires a snapshot produced by V53StepEngine.snapshot()');
  }
}

function createV53StepEngineFactory(source, opts = {}) {
  const r = compileDpp(source, opts);
  if (!r.ok) {
    const msg = (r.diagnostics || []).map((d) => (d.code || 'ERR') + ': ' + (d.message || '')).join(' | ');
    const err = new Error('MODEL_INVALID: ' + msg);
    err.code = 'MODEL_INVALID';
    err.diagnostics = r.diagnostics;
    throw err;
  }
  const compilation = r.compilation;
  return {
    compilation,
    createSession(sessionOpts = {}) {
      return new V53StepEngine(compilation, sessionOpts);
    },
    compilePropertyExpr(exprText, beforeAfter = false) {
      return propertyAst(source, exprText, beforeAfter);
    },
  };
}

module.exports = { V53StepEngine, createV53StepEngineFactory };
