'use strict';
// Thin C5 adapter over SML-generated VsCodeLiveCheckMachine (design/sml/model/VsCodeLiveCheck.dpp).
const { VsCodeLiveCheckMachine } = require('./vscode-live-check-machine.cjs');

function createLiveCheckController(hooks = {}, { debounceMs = 400 } = {}) {
  const machine = new VsCodeLiveCheckMachine();
  machine.start();
  let timer = null;
  let seq = 0;

  const clearTimer = () => {
    if (timer !== null) {
      clearTimeout(timer);
      timer = null;
    }
  };
  const call = (fn, payload) => { if (typeof fn === 'function') fn(payload); };

  function handle(ev, args = {}, payload) {
    const r = machine.dispatch(ev, args);
    if (!r.ok) return { ok: false, code: r.code, state: machine.state };
    for (const tr of r.fired || []) {
      switch (tr) {
        case 'CheckNow':
        case 'DebounceFire': {
          clearTimer();
          const mySeq = ++seq;
          call(hooks.onCheck, { doc: payload, seq: mySeq });
          break;
        }
        case 'Edit': {
          clearTimer();
          timer = setTimeout(() => {
            timer = null;
            handle('DEBOUNCE_FIRE', {}, payload);
          }, debounceMs);
          break;
        }
        case 'ApplyResult': {
          call(hooks.onApplyResult, payload);
          break;
        }
        case 'DropStale':
          break;
        case 'Dispose': {
          clearTimer();
          seq++;
          break;
        }
      }
    }
    return { ok: true, fired: r.fired, state: machine.state };
  }

  return {
    checkNow: (doc) => handle('CHECK_NOW', {}, doc),
    edit: (doc) => handle('EDIT', {}, doc),
    checkDone: (checkSeq, result) => handle('CHECK_DONE', { isCurrent: checkSeq === seq }, result),
    dispose: () => handle('DISPOSE', {}),
    get state() { return machine.state; },
    get checking() { return machine.v.checking; },
  };
}

module.exports = { createLiveCheckController };
