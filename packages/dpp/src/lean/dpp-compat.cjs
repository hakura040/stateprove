'use strict';
// Thin DPP API compatibility adapter for Lean 4 generator & certificate builders.
// Uses @stateprove/dpp (pure V53 execution core, NO proprietary codegen/conformance).
const { compileDpp, modelOf } = require('../dpp-adapter.cjs');
const { createV53StepEngineFactory } = require('../v53-step-engine.cjs');
const { proveDpp } = require('../index.cjs');
const core = require('@stateprove/core');

function createDppCompat() {
  return {
    ir(source, opts = {}) {
      const r = compileDpp(source, opts);
      if (!r.ok) return { ok: false, diagnostics: r.diagnostics };
      return { ok: true, ir: r.compilation.ir };
    },
    model(source, opts = {}) {
      try {
        return { ok: true, model: modelOf(source, opts) };
      } catch (e) {
        return { ok: false, code: e.code || 'MODEL_INVALID', diagnostics: e.diagnostics || [] };
      }
    },
    modelOf(source, opts = {}) {
      return modelOf(source, opts);
    },
    session(source, opts = {}) {
      return createV53StepEngineFactory(source, opts).createSession();
    },
    run(source, ops = []) {
      const eng = createV53StepEngineFactory(source).createSession();
      const steps = [];
      for (const op of ops) {
        let r;
        if (op.kind === 'start') r = eng.start(op.inputs || {});
        else if (op.kind === 'dispatch') {
          if (op.inputs) eng.setInputs(op.inputs);
          r = eng.dispatch(op.event, op.arguments || op.args || {});
        } else if (op.kind === 'setInputs') r = eng.setInputs(op.inputs || {});
        else if (op.kind === 'advance') r = eng.advance(op.duration);
        else r = { ok: false, code: 'UNKNOWN_OP' };
        // each step with the state and the values (the variables and the inputs) after it, as crossCheck (AT-LEAN-05) reads them (before:
        // the snapshot alone, and crossCheck stopped on values of undefined); a start that failed has no snapshot
        let snap = null; try { snap = eng.snapshot(); } catch { snap = null; }
        steps.push({ ...r, snapshot: snap, state: snap ? snap.leafState : r.state, values: snap ? { ...snap.variables, ...snap.inputs } : undefined });
        if (!snap) break;
      }
      let snap = null; try { snap = eng.snapshot(); } catch { snap = null; }
      if (!snap) return { ok: false, steps, final: null };
      return {
        ok: steps.every((s) => s.ok),
        steps,
        final: {
          state: snap.leafState,
          values: snap.variables,
          inputs: snap.inputs,
          logicalTime: snap.logicalTime,
          timers: snap.timers,
        },
      };
    },
  };
}

// Compatibility bridge matching SML prove-smt.cjs surface for lean-ic3-certificate.cjs
const PROVE_COMPAT = {
  ...core,
  modelOf(_api, src) {
    return modelOf(src);
  },
  prove(_api, src, opts = {}) {
    return proveDpp(src, opts);
  },
};

module.exports = { DPP: createDppCompat(), createDppCompat, PROVE_COMPAT };
