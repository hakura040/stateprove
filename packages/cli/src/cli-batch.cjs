'use strict';
// Thin C5 adapter over SML-generated CliBatchRunMachine (design/sml/model/CliBatchRun.dpp).
const { CliBatchRunMachine } = require('./cli-batch-machine.cjs');

function createCliBatchTracker({ strictCi = false } = {}) {
  const machine = new CliBatchRunMachine();
  machine.start();
  const send = (ev, args = {}) => machine.dispatch(ev, args);

  function apply(ev, args = {}) {
    const r = send(ev, args);
    for (const tr of r.fired || []) {
      switch (tr) {
        case 'Start':
        case 'RecordPass':
        case 'RecordFail':
        case 'RecordIncompleteStrict':
        case 'RecordIncompleteRelaxed':
        case 'RecordError':
        case 'FinishError':
        case 'FinishFail':
        case 'FinishIncomplete':
        case 'FinishPass':
          break;
      }
    }
    return r;
  }

  apply('START');

  function recordExitCode(code) {
    if (code === 0) apply('RECORD_PASS');
    else if (code === 1) apply('RECORD_FAIL');
    else apply('RECORD_ERROR');
  }

  function recordIncomplete() {
    apply('RECORD_INCOMPLETE', { strictCi: !!strictCi });
  }

  function finish() {
    apply('FINISH');
    return machine.v.exitCode;
  }

  return {
    recordExitCode,
    recordIncomplete,
    finish,
    get state() { return machine.state; },
    get flags() { return { ...machine.v }; },
  };
}

module.exports = { createCliBatchTracker };
