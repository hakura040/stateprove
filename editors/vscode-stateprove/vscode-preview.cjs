'use strict';
// Thin C5 adapter over SML-generated VsCodePreviewMachine (design/sml/model/VsCodePreview.dpp).
const { VsCodePreviewMachine } = require('./vscode-preview-machine.cjs');

function createPreviewController(hooks = {}, { debounceMs = 400 } = {}) {
  const machine = new VsCodePreviewMachine();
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
        case 'Open': {
          clearTimer();
          const mySeq = ++seq;
          call(hooks.onCreatePanel, payload);
          call(hooks.onRender, { doc: payload, seq: mySeq });
          break;
        }
        case 'Reveal': {
          clearTimer();
          const mySeq = ++seq;
          call(hooks.onRevealPanel, payload);
          call(hooks.onRender, { doc: payload, seq: mySeq });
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
        case 'Refresh':
        case 'DebounceFire': {
          clearTimer();
          const mySeq = ++seq;
          call(hooks.onRender, { doc: payload, seq: mySeq });
          break;
        }
        case 'RenderCurrent': {
          call(hooks.onPostResult, payload);
          break;
        }
        case 'RenderStale':
          break;
        case 'Dispose': {
          clearTimer();
          seq++;
          call(hooks.onDispose, payload);
          break;
        }
      }
    }
    return { ok: true, fired: r.fired, state: machine.state };
  }

  return {
    open: (doc) => handle('OPEN', {}, doc),
    edit: (doc) => handle('EDIT', {}, doc),
    refresh: (doc) => handle('REFRESH', {}, doc),
    renderDone: (renderSeq, result) => handle('RENDER_DONE', { isCurrent: renderSeq === seq }, result),
    dispose: () => handle('DISPOSE', {}),
    get isOpen() { return machine.v.panelOpen; },
    get state() { return machine.state; },
  };
}

module.exports = { createPreviewController };
