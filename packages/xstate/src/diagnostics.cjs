'use strict';

// Validate state paths against the declaration, independently of reachability.
// XState uses a backslash to escape dots inside an individual node key.
function validReference(node, value) {
  if (typeof value === 'string') {
    for (const part of value.match(/(?:\\.|[^.])+/g) || []) {
      const name = part.replace(/\\(.)/g, '$1');
      if (!Object.hasOwn(node.states, name)) return false;
      node = node.states[name];
      if (node.type === 'history') return false;
    }
    return !!value && !/(^|[^\\])\.(\.|$)|^\./.test(value);
  }
  if (!value || typeof value !== 'object' || Array.isArray(value)) return false;
  const keys = Object.keys(value);
  return keys.length > 0 && (keys.length === 1 || node.type === 'parallel') &&
    keys.every(k => Object.hasOwn(node.states, k) && validReference(node.states[k], value[k]));
}

function diagnostics(machine, options) {
  const warnings = [];
  const used = new Set();
  let triggered = false;
  const refs = [['target', options.target], ['liveness.from', options.liveness?.from],
    ['liveness.to', options.liveness?.to]];
  for (const [field, value] of refs) {
    if (value !== undefined && !validReference(machine.root, value)) {
      warnings.push({ code: 'UNKNOWN_STATE_REFERENCE', field, value });
    }
  }
  return {
    warnings,
    visit(snapshot) {
      if (options.liveness?.from && snapshot.matches(options.liveness.from)) triggered = true;
    },
    used,
    finish(result) {
      if (result.result !== 'EXHAUSTED') return;
      if (options.liveness?.from && !triggered) {
        warnings.push({ code: 'UNREACHABLE_TRIGGER', field: 'liveness.from', value: options.liveness.from });
        warnings.push({ code: 'VACUOUS_PROPERTY', field: 'liveness' });
      }
      for (const type of new Set(options.events.map(e => e.type))) {
        if (!used.has(type)) warnings.push({ code: 'UNUSED_EVENT', value: type });
      }
    },
  };
}
module.exports = { diagnostics, validReference };
