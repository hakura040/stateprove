'use strict';
// XState v5 machine config -> Stateprove TransitionSystemIR compiler.
const { Unsupported } = require('@stateprove/core');
const { parseExpr } = require('./expr-parser.cjs');

const { eventParameters, parameters } = require('./event-parameters.cjs');
const payload = Symbol('payload');
const { callbackExpr, callbackAssignment } = require('./callback-ast.cjs');

function normalizeConfig(machineOrConfig) {
  if (!machineOrConfig || typeof machineOrConfig !== 'object') {
    throw new Unsupported('Expected an XState v5 machine or machine config object');
  }
  const cfg = machineOrConfig.config ? machineOrConfig.config : machineOrConfig;
  const impl = machineOrConfig.implementations || {};
  return { cfg, impl };
}

function astUsesOnlyVars(node, varTypes) {
  if (!node || typeof node !== 'object') return true;
  if (node.kind === 'Literal') return true;
  if (node.kind === 'NameExpression') {
    const p = Array.isArray(node.parts) ? node.parts[0] : node.name;
    return varTypes.has(p);
  }
  if (node.kind === 'UnaryExpression') return astUsesOnlyVars(node.operand || node.argument || node.expression, varTypes);
  if (node.kind === 'BinaryExpression') return astUsesOnlyVars(node.left, varTypes) && astUsesOnlyVars(node.right, varTypes);
  if (node.kind === 'ConditionalExpression') return astUsesOnlyVars(node.test, varTypes) && astUsesOnlyVars(node.consequent, varTypes) && astUsesOnlyVars(node.alternate, varTypes);
  if (node.kind === 'CallExpression') return (node.args || []).every((a) => astUsesOnlyVars(a, varTypes));
  return false;
}

function parseActions(actions, varTypes, impl, abs, snapshotName) {
  if (!actions) return null;
  const list = Array.isArray(actions) ? actions : [actions];
  const stmts = [];
  for (let act of list) {
    if (!act) continue;
    // Resolve named action from XState v5 setup({ actions: { ... } })
    if (typeof act === 'string' && impl.actions && impl.actions[act]) {
      act = impl.actions[act];
    } else if (act && typeof act === 'object' && typeof act.type === 'string' && impl.actions && impl.actions[act.type]) {
      act = impl.actions[act.type];
    }
    let assignment = (act.type === 'xstate.assign' && act.params && act.params.assignment)
      || (act.type === 'assign' && act.assignment)
      || (act.assignment && (typeof act.assignment === 'object' || typeof act.assignment === 'function') ? act.assignment : null);
    const parsed = typeof assignment === 'function' || typeof assignment === 'string';
    if (parsed) {
      try { assignment = callbackAssignment(assignment, impl[payload]); }
      catch (e) {
        if (abs) continue;
        throw new Unsupported('Unsupported assign callback: ' + e.message);
      }
    }
    if (!assignment || typeof assignment !== 'object') {
      if (abs) continue;
      throw new Unsupported('Side-effect or non-assign action is not supported: ' + (typeof act === 'function' ? act.name || 'anonymous' : JSON.stringify(act)));
    }
    // All right-hand sides of one XState assign read the same context.
    // Save only fields already overwritten when a later expression reads them.
    const written = new Set();
    const saves = new Map();
    const updates = [];
    function preserveReads(node) {
      if (!node || typeof node !== 'object') return;
      if (node.kind === 'NameExpression') {
        const name = node.parts[0];
        if (written.has(name)) {
          if (!saves.has(name)) saves.set(name, snapshotName(name));
          node.parts[0] = saves.get(name);
        }
        return;
      }
      for (const child of Object.values(node)) preserveReads(child);
    }
    for (const [k, rhs] of Object.entries(assignment)) {
      if (!varTypes.has(k)) {
        if (abs) continue;
        throw new Unsupported('Assign target not declared in context: ' + k);
      }
      let ast;
      if (parsed) ast = rhs;
      else if (typeof rhs === 'number') ast = { kind: 'Literal', literalType: Number.isInteger(rhs) ? 'int' : 'real', value: rhs };
      else if (typeof rhs === 'boolean') ast = { kind: 'Literal', literalType: 'bool', value: rhs };
      else if (typeof rhs === 'string' &&
          (act.type === 'xstate.assign' || varTypes.get(k) === 'string' && !/^(?:context|ctx)\.|^['"]/.test(rhs.trim()))) {
        if (varTypes.get(k) !== 'string') throw new Unsupported('String assigned to non-string field ' + k);
        ast = { kind: 'Literal', literalType: 'string', value: rhs };
      } else {
        try {
          ast = typeof rhs === 'function' ? callbackExpr(rhs, impl[payload]) : parseExpr(rhs, impl[payload]);
          if (abs && !astUsesOnlyVars(ast, varTypes)) continue;
        } catch (e) {
          if (abs) continue;
          throw new Unsupported('Unsupported assign expression for "' + k + '": ' + (e.message || e));
        }
      }
      preserveReads(ast);
      updates.push({ kind: 'AssignmentStatement', target: k, expression: ast });
      written.add(k);
    }
    for (const [name, target] of saves) {
      stmts.push({ kind: 'AssignmentStatement', target, expression: { kind: 'NameExpression', parts: [name] } });
    }
    stmts.push(...updates);
  }
  return stmts.length ? { kind: 'Block', statements: stmts } : null;
}

function parseGuardCombinator(guard, varTypes, impl, abs) {
  if (!guard || (typeof guard !== 'function' && typeof guard !== 'object')) return undefined;
  const checkName = guard.check && typeof guard.check === 'function' ? guard.check.name : null;
  const gType = typeof guard.type === 'string' ? guard.type : null;
  const kind = (checkName === 'checkAnd' || gType === 'xstate.and') ? 'AND'
    : (checkName === 'checkOr' || gType === 'xstate.or') ? 'OR'
    : (checkName === 'checkNot' || gType === 'xstate.not') ? 'NOT'
    : null;
  if (!kind) return undefined;

  const rawSubs = Array.isArray(guard.guards)
    ? guard.guards
    : (guard.params && Array.isArray(guard.params.guards) ? guard.params.guards
      : (guard.params && guard.params.guard !== undefined ? [guard.params.guard]
        : (guard.guard !== undefined ? [guard.guard] : [])));
  if (!rawSubs.length) {
    if (abs) return null;
    throw new Unsupported('Empty guard combinator: ' + kind);
  }
  const subs = [];
  for (const sg of rawSubs) {
    const parsed = parseGuard(sg, varTypes, impl, abs);
    if (!parsed) {
      if (abs) return null;
      throw new Unsupported('Unsupported sub-guard in ' + kind + ' combinator');
    }
    subs.push(parsed);
  }
  if (kind === 'NOT') {
    return { kind: 'UnaryExpression', operator: 'NOT', operand: subs[0] };
  }
  return subs.reduce((acc, cur) => ({ kind: 'BinaryExpression', operator: kind, left: acc, right: cur }));
}

function parseGuard(guard, varTypes, impl = {}, abs = false) {
  if (!guard) return null;
  try {
    // Handle XState v5 guard combinators (and / or / not) BEFORE generic function extraction
    const comb = parseGuardCombinator(guard, varTypes, impl, abs);
    if (comb !== undefined) return comb;

    let ast = null;
    if (typeof guard === 'string') {
      if (impl.guards && impl.guards[guard]) return parseGuard(impl.guards[guard], varTypes, impl, abs);
      ast = parseExpr(guard, impl[payload]);
    } else if (typeof guard === 'function') {
      ast = callbackExpr(guard, impl[payload]);
    } else if (typeof guard === 'object' && typeof guard.type === 'string' && impl.guards && impl.guards[guard.type]) {
      return parseGuard(impl.guards[guard.type], varTypes, impl, abs);
    } else if (typeof guard === 'object' && typeof guard.predicate === 'function') {
      ast = callbackExpr(guard.predicate, impl[payload]);
    } else {
      if (abs) return null;
      throw new Unsupported('Unsupported guard form: ' + JSON.stringify(guard));
    }
    if (abs && !astUsesOnlyVars(ast, varTypes)) return null;
    return ast;
  } catch (e) {
    if (abs) return null;
    if (e instanceof Unsupported) throw e;
    throw new Unsupported('Unsupported guard expression: ' + (e.message || e));
  }
}

// #id and #id.child.path as XState v5 reads them: the id of a state node (its own id, or else the id of the machine and the path), then
// the children along the path (before: the first part was replaced by the machine id whatever it named, so #pp.Y of a state with id pp
// went to the top-level state Y when there was one: another machine, and a wrong PROVED or FAILS)
function resolveTarget(rawTarget, currentPath, rootName, allStateNames, idMap = new Map()) {
  if (!rawTarget) return null;
  const t = String(rawTarget);
  if (t.startsWith('#')) {
    const whole = idMap.get(t.slice(1));
    if (whole) return whole;
    const [head, ...rest] = t.slice(1).split('.');
    const base = idMap.get(head);
    const cand = base && [base, ...rest].join('.');
    if (cand && allStateNames.has(cand)) return cand;
    throw new Unsupported('Cannot resolve target state: ' + rawTarget + ' from ' + currentPath);
  }
  if (t.startsWith('.')) {
    const cand = currentPath + t;
    if (allStateNames.has(cand)) return cand;
  }
  // Sibling resolution (standard XState relative target)
  const parts = currentPath.split('.');
  for (let i = parts.length - 1; i >= 1; i--) {
    const cand = parts.slice(0, i).join('.') + '.' + t;
    if (allStateNames.has(cand)) return cand;
  }
  const direct = rootName + '.' + t;
  if (allStateNames.has(direct)) return direct;
  if (allStateNames.has(t)) return t;
  throw new Unsupported('Cannot resolve target state: ' + rawTarget + ' from ' + currentPath);
}

function xstateToIR(machineOrConfig, opts = {}) {
  const abs = !!(opts && opts.abstractEffects);
  const { cfg, impl } = normalizeConfig(machineOrConfig);
  if (cfg.type === 'parallel') throw new Unsupported('Parallel states (type: "parallel") are not supported in the initial subset');
  if (cfg.invoke && !abs) throw new Unsupported('Async invoke is not supported');
  const rootName = (typeof cfg.id === 'string' && cfg.id.trim()) ? cfg.id.trim() : 'Machine';
  if (!cfg.states || typeof cfg.states !== 'object' || !Object.keys(cfg.states).length) {
    throw new Unsupported('Machine must declare at least one state in states');
  }
  if (typeof cfg.context === 'function') throw new Unsupported('Dynamic context requires concrete inputs');
  if (Object.values(cfg.states).some(state => state.type === 'final') &&
      (cfg.on || cfg.after || cfg.always || cfg.exit)) {
    throw new Unsupported('Root transitions or exit with a top-level final state require completion semantics');
  }
  const values = [];
  const varTypes = new Map();
  const snapshots = new Map();
  let nextSnapshot = 0;
  function snapshotName(name) {
    if (!snapshots.has(name)) {
      let temp;
      do {
        temp = 'spOld' + nextSnapshot++;
      } while (varTypes.has(temp));
      const original = values.find(v => v.name === name);
      values.push({ ...original, name: temp });
      snapshots.set(name, temp);
    }
    return snapshots.get(name);
  }

  if (cfg.context && typeof cfg.context === 'object') {
    for (const [name, val] of Object.entries(cfg.context)) {
      if (typeof val === 'boolean') {
        values.push({ name, storage: 'var', type: 'bool', initial: { type: 'bool', value: val } });
        varTypes.set(name, 'bool');
      } else if (typeof val === 'number' && Number.isFinite(val)) {
        const ty = Number.isInteger(val) ? 'int' : 'real';
        values.push({ name, storage: 'var', type: ty, initial: { type: ty, value: val } });
        varTypes.set(name, ty);
      } else if (typeof val === 'string') {
        values.push({ name, storage: 'var', type: 'string', initial: { type: 'string', value: val } });
        varTypes.set(name, 'string');
      } else if (!abs) {
        throw new Unsupported(`Context property "${name}" has unsupported type (${Array.isArray(val) ? 'array' : typeof val}); only finite number, boolean, and string are supported`);
      }
    }
  }

  const states = [];
  const timers = [];
  const rawTransitions = [];
  const eventSet = new Set();
  const stateNodes = [];
  const idMap = new Map();

  function walkState(name, parent, node) {
    if (!node || typeof node !== 'object') node = {};
    const nodeId = parent === null ? rootName : (typeof node.id === 'string' ? node.id : name);
    idMap.set(nodeId, name); // a later node of the same id wins, as in XState (its idMap is filled parent first, children in order)
    if (node.type === 'parallel') throw new Unsupported(`Parallel state "${name}" is not supported in the initial subset`);
    if (node.invoke && !abs) throw new Unsupported(`State "${name}" uses async invoke, which is not supported`);
    // a history state restores the last child, which the model here does not keep (before: it was taken as a plain leaf, and a
    // transition to it went to that leaf); onDone of a composite runs when a final child is reached, which the model here does not
    // make (before: dropped without a word, so its actions were never checked). Both refused; onDone is abstracted with --abstract
    if (node.type === 'history') throw new Unsupported(`History state "${name}" (type: "history") is not supported`);
    if (node.onDone && !abs) throw new Unsupported(`State "${name}" has onDone (completion of a final child), which is not supported; --abstract takes it as an environment event`);

    const childEntries = node.states && typeof node.states === 'object' ? Object.entries(node.states) : [];
    const leaf = childEntries.length === 0;
    let initialChild = null;
    if (!leaf) {
      const childKeys = new Set(childEntries.map(([k]) => k));
      if (typeof node.initial === 'string' && childKeys.has(node.initial)) {
        initialChild = name + '.' + node.initial;
      } else if (node.initial !== undefined) {
        if (abs) initialChild = name + '.' + childEntries[0][0];
        else throw new Unsupported(`Initial state "${String(node.initial)}" is not a direct child of "${name}"`);
      } else {
        initialChild = name + '.' + childEntries[0][0];
      }
    }

    const entryStmts = [];
    const exitStmts = [];
    const parsedEntry = parseActions(node.entry, varTypes, impl, abs, snapshotName);
    if (parsedEntry) entryStmts.push(...parsedEntry.statements);
    const parsedExit = parseActions(node.exit, varTypes, impl, abs, snapshotName);
    if (parsedExit) exitStmts.push(...parsedExit.statements);

    // Abstract async `invoke` onDone / onError into nondeterministic environment events when abstractEffects is enabled
    if (abs && node.invoke) {
      const invList = Array.isArray(node.invoke) ? node.invoke : [node.invoke];
      const shortSt = name.slice(name.lastIndexOf('.') + 1).replace(/[^A-Za-z0-9_]/g, '_');
      invList.forEach((inv, idx) => {
        if (!inv || typeof inv !== 'object') return;
        const suffix = invList.length > 1 ? '_' + idx : '';
        if (inv.onDone) {
          const ev = `INVOKE_DONE_${shortSt}${suffix}`;
          eventSet.add(ev);
          const list = Array.isArray(inv.onDone) ? inv.onDone : [inv.onDone];
          const branchGroup = `invoke_done:${name}:${ev}`;
          for (const tr of list) {
            const obj = typeof tr === 'string' ? { target: tr } : tr;
            rawTransitions.push({ source: name, triggerKind: 'event', trigger: ev, obj, branchGroup });
          }
        }
        if (inv.onError) {
          const ev = `INVOKE_ERROR_${shortSt}${suffix}`;
          eventSet.add(ev);
          const list = Array.isArray(inv.onError) ? inv.onError : [inv.onError];
          const branchGroup = `invoke_error:${name}:${ev}`;
          for (const tr of list) {
            const obj = typeof tr === 'string' ? { target: tr } : tr;
            rawTransitions.push({ source: name, triggerKind: 'event', trigger: ev, obj, branchGroup });
          }
        }
      });
    }

    // Abstract composite `onDone` in abstractEffects mode
    if (abs && node.onDone) {
      const shortSt = name.slice(name.lastIndexOf('.') + 1).replace(/[^A-Za-z0-9_]/g, '_');
      const ev = `STATE_DONE_${shortSt}`;
      eventSet.add(ev);
      const list = Array.isArray(node.onDone) ? node.onDone : [node.onDone];
      const branchGroup = `state_done:${name}:${ev}`;
      for (const tr of list) {
        const obj = typeof tr === 'string' ? { target: tr } : tr;
        rawTransitions.push({ source: name, triggerKind: 'event', trigger: ev, obj, branchGroup });
      }
    }

    // Handle `after` timers (including named delays from setup({ delays: { ... } }))
    if (node.after && typeof node.after === 'object') {
      let idx = 0;
      for (const [delayKey, spec] of Object.entries(node.after)) {
        let ms = Number(delayKey);
        if ((!Number.isSafeInteger(ms) || ms < 0) && impl.delays && Object.prototype.hasOwnProperty.call(impl.delays, delayKey)) {
          const dVal = impl.delays[delayKey];
          if (typeof dVal === 'number') ms = dVal;
          else if (typeof dVal === 'function') {
            try {
              const expr = callbackExpr(dVal);
              if (expr.literalType === 'int') ms = expr.value;
            } catch {}
          }
        }
        if (!Number.isSafeInteger(ms) || ms < 0) {
          if (abs) ms = 1000;
          else throw new Unsupported(`Dynamic or non-integer after delay "${delayKey}" in state "${name}" is not supported`);
        }
        const timerName = name + '.after_' + String(delayKey).replace(/[^A-Za-z0-9_]/g, '_') + (idx > 0 ? '_' + idx : '');
        idx++;
        timers.push({ name: timerName, owner: name, state: name });
        entryStmts.push({ kind: 'TimerStartStatement', timer: timerName.split('.'), duration: { kind: 'Literal', literalType: 'duration', value: ms } });
        exitStmts.push({ kind: 'TimerCancelStatement', timer: timerName.split('.') });
        const list = Array.isArray(spec) ? spec : [spec];
        const branchGroup = `after:${name}:${timerName}`;
        for (const tr of list) {
          const obj = typeof tr === 'string' ? { target: tr } : tr;
          rawTransitions.push({ source: name, triggerKind: 'timeout', trigger: 'timeout(' + timerName + ')', obj, branchGroup });
        }
      }
    }

    // Handle `always` (auto) transitions
    if (node.always) {
      const list = Array.isArray(node.always) ? node.always : [node.always];
      const branchGroup = `always:${name}`;
      for (const tr of list) {
        const obj = typeof tr === 'string' ? { target: tr } : tr;
        rawTransitions.push({ source: name, triggerKind: 'auto', trigger: 'auto', obj, branchGroup });
      }
    }

    // Handle `on` event transitions
    if (node.on && typeof node.on === 'object') {
      for (const [evName, spec] of Object.entries(node.on)) {
        eventSet.add(evName);
        const list = Array.isArray(spec) ? spec : [spec];
        const branchGroup = `on:${name}:${evName}`;
        for (const tr of list) {
          const obj = typeof tr === 'string' ? { target: tr } : tr;
          rawTransitions.push({ source: name, triggerKind: 'event', trigger: evName, obj, branchGroup });
        }
      }
    }

    let invariant = null;
    if (node.meta && typeof node.meta.invariant === 'string' && node.meta.invariant.trim()) {
      invariant = parseExpr(node.meta.invariant);
    }

    stateNodes.push({
      name,
      parent,
      leaf,
      initialChild,
      entry: entryStmts.length ? { kind: 'Block', statements: entryStmts } : null,
      exit: exitStmts.length ? { kind: 'Block', statements: exitStmts } : null,
      invariant,
    });

    for (const [childName, childNode] of childEntries) {
      walkState(name + '.' + childName, name, childNode);
    }
  }

  walkState(rootName, null, cfg);
  states.push(...stateNodes);
  const allStateNames = new Set(states.map((s) => s.name));
  const leafSet = new Set(states.filter((s) => s.leaf).map((s) => s.name));

  // Compile transitions honoring XState v5 first-match semantics on guarded transition arrays
  const transitions = [];
  const schemas = eventParameters(opts.eventParameters,eventSet,varTypes);
  const branchState = new Map();
  rawTransitions.forEach((rt, idx) => {
    const obj = rt.obj || {};
    const bKey = rt.branchGroup || `single:${idx}`;
    if (!branchState.has(bKey)) branchState.set(bKey, { priorGuards: [], unconditionalSeen: false });
    const bs = branchState.get(bKey);
    if (bs.unconditionalSeen) return; // Unreachable branch after an unconditional fallback in XState v5

    let target = null;
    if (obj.target) {
      try {
        target = resolveTarget(obj.target, rt.source, rootName, allStateNames, idMap);
      } catch (e) {
        if (abs) return;
        throw e;
      }
    }

    const fields = rt.triggerKind === 'event' && schemas.get(rt.trigger);
    const scope = fields ? { ...impl, [payload]: fields } : impl;
    const ownGuard = parseGuard(obj.guard, varTypes, scope, abs);
    let effectiveGuard = ownGuard;
    if (bs.priorGuards.length > 0) {
      let negAll = null;
      for (const pg of bs.priorGuards) {
        const neg = { kind: 'UnaryExpression', operator: 'NOT', operand: pg };
        negAll = negAll ? { kind: 'BinaryExpression', operator: 'AND', left: negAll, right: neg } : neg;
      }
      effectiveGuard = effectiveGuard
        ? { kind: 'BinaryExpression', operator: 'AND', left: negAll, right: effectiveGuard }
        : negAll;
    }
    if (ownGuard === null) {
      bs.unconditionalSeen = true;
    } else {
      bs.priorGuards.push(ownGuard);
    }

    // a target that contains the source (C from C.C1): XState exits and enters the target again (its transition domain is the parent of
    // the target), V53 keeps it (the states between the leaf and the target only); there is no form of it here, so it is refused
    // (before: converted as V53 reads it, the entry of C not run again: a wrong PROVED where the actor breaks the invariant)
    if (target && rt.source.startsWith(target + '.')) {
      if (abs) return;
      throw new Unsupported('A transition from ' + rt.source + ' to its ancestor ' + target + ' (XState enters the ancestor again)');
    }
    if (target === rt.source && obj.reenter !== true) {
      if (!leafSet.has(target)) throw new Unsupported('Compound self transition: ' + target);
      target = null;
    }
    const kind = target ? 'external' : 'internal';
    const depth = rt.source.split('.').length;
    const exact = leafSet.has(rt.source) ? 1 : 0;
    // XState v5: a transition to a descendant of its own state does not exit that state unless reenter: true (target '.B' from P
    // keeps P, its entry not run again). Here it is a transition from the descendants of P (source P.*): the states exited and entered
    // are then those between the leaf and the target, as XState (before: external from P, P exited and entered again: a false FAILS)
    const local = target && target.startsWith(rt.source + '.') && obj.reenter !== true;
    transitions.push({
      id: 'T' + idx + '_' + rt.source.replace(/\./g, '_') + '_' + String(rt.trigger).replace(/[^A-Za-z0-9_]/g, '_'),
      source: local ? rt.source + '.*' : rt.source,
      sourceKind: local ? 'descendants' : 'state',
      trigger: rt.trigger,
      triggerKind: rt.triggerKind,
      kind,
      target,
      rank: [1, depth, exact],
      guard: effectiveGuard,
      action: parseActions(obj.actions, varTypes, scope, abs, snapshotName),
    });
  });

  return {
    name: rootName,
    initial: rootName,
    enums: [],
    values,
    events: [...eventSet].map((name) => ({ name, parameters: parameters(schemas.get(name)) })),
    timers,
    limits: { microsteps: 64, evaluations: 100000 },
    states,
    transitions,
  };
}

module.exports = { xstateToIR };
