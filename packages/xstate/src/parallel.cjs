'use strict';
const { proveParallel, proveParallelAuto, proveParallelIC3, proveGuarded, snapshotKey } = require('@stateprove/core');

function supported(ok) {
  if (!ok) throw new TypeError('Expected flat XState machines with static event targets only');
}
function fields(config, keys) {
  supported(Object.keys(config).every(k => keys.includes(k)));
}
function compile(machine) {
  const { config, root } = machine;
  fields(config, ['id','initial','states','types','description','version']);
  supported(typeof config.initial === 'string' && config.id && root);
  const events = new Set();
  const transitions = [];
  for (const [from, node] of Object.entries(root.states)) {
    fields(node.config, ['on','description','type','id']);
    supported(node.type === 'atomic');
    for (const [event, raw] of Object.entries(node.config.on || {})) {
      supported(event && !event.includes('*') && !event.startsWith('xstate.'));
      if (typeof raw !== 'string') {
        supported(raw && typeof raw.target === 'string');
        fields(raw, ['target','description']);
      }
      const rules = node.transitions.get(event);
      supported(rules?.length === 1 && rules[0].target?.length === 1);
      const target = rules[0].target[0];
      supported(target.parent === root);
      events.add(event);
      transitions.push({ from, event, to: target.key });
    }
  }
  return { id: config.id, states: Object.keys(root.states), initial: config.initial,
    events: [...events], transitions };
}

function guarded(machine) {
  const { initialTransition, transition } = require('xstate');
  fields(machine.config, ['id','initial','states','types','description','version','context']);
  supported(typeof machine.config.initial === 'string' && machine.config.id);
  const events = new Set();
  for (const node of Object.values(machine.root.states)) {
    fields(node.config, ['on','description','type','id']);
    supported(node.type === 'atomic');
    for (const [event, rules] of node.transitions) {
      supported(event && !event.includes('*') && !event.startsWith('xstate.'));
      events.add(event);
      for (const rule of rules) {
        supported(rule.actions.every(a => a?.type === 'xstate.assign' && typeof a.resolve === 'function'));
        supported(!rule.target || (rule.target.length === 1 && rule.target[0].parent === machine.root));
      }
    }
  }
  function checked([snapshot, effects]) {
    supported(!effects.length && !Object.keys(snapshot.children).length && snapshot.status === 'active');
    return snapshot;
  }
  return { id:machine.config.id, initial:checked(initialTransition(machine)), events:[...events],
    step(s, type) { return s.can({type}) ? checked(transition(machine,s,{type})) : null; } };
}

function proveParallelXState(machines, options) {
  const hierarchy = options?.hierarchical === true;
  const dynamic = !hierarchy && options?.guarded === true;
  if (options?.portfolio && options.symbolic) {
    throw new TypeError('Use portfolio without forced symbolic mode');
  }
  if (options?.symbolic && (options.shared !== undefined || options.rotation !== undefined || options.symmetry !== undefined || options.por || options.strategy)) {
    throw new TypeError('Use symbolic safety without explicit reductions');
  }
  const adapter = hierarchy && require('./hierarchy.cjs');
  const original = options;
  const compiled = hierarchy ? adapter.compileHierarchy(machines,options) : null;
  if (compiled?.result) return compiled.result;
  if (hierarchy) {
    machines = compiled.machines;
    options = compiled.options;
  }
  const models = hierarchy ? compiled.models : machines.map(dynamic ? guarded : compile);
  const prove = dynamic ? proveGuarded : options?.portfolio ? proveParallelAuto : options?.symbolic ? proveParallelIC3 : proveParallel;
  const result = prove(models, options);
  if (result.result !== 'FAILS') return result;
  const { createActor } = require('xstate');
  const actors = [];
  const replay = [];
  try {
    for (const machine of machines) actors.push(createActor(machine).start());
    const values = () => actors.map(a => a.getSnapshot().value);
    const enabled = type => models.every((m,i) => !m.events.includes(type) ||
      (actors[i].getSnapshot().status === 'active' && actors[i].getSnapshot().can({ type })));
    const verify = (ok) => { if (!ok) throw Error('XState replay mismatch'); };
    const expected = models.map(m => m.initial);
    function record(event) {
      const actual = values();
      for (const [i,actor] of actors.entries()) {
        const snapshot = actor.getSnapshot();
        if (hierarchy) verify(adapter.keyOf(snapshot) === expected[i]);
        else {
          verify(snapshot.status === 'active');
          verify(dynamic ? snapshotKey(snapshot) === result.snapshots[replay.length][i] : actual[i] === expected[i]);
        }
      }
      const step = {event, states:Object.fromEntries(models.map((m,i)=>[m.id,actual[i]]))};
      if (hierarchy) step.contexts = Object.fromEntries(models.map((m,i)=>[m.id,actors[i].getSnapshot().context]));
      replay.push(step);
    }
    record(null);
    for (const type of result.trace) {
      verify(enabled(type));
      models.forEach((m,i) => {
        if (!m.events.includes(type)) return;
        if (!dynamic) expected[i] = m.transitions.find(t => t.from === expected[i] && t.event === type).to;
        actors[i].send({ type });
      });
      record(type);
    }
    if (result.code === 'DEADLOCK') verify(!models.some(m => m.events.some(enabled)));
    else if (hierarchy) {
      result.index = compiled.origins[result.index];
      // Recheck the user's original predicate independently of the expanded table.
      for (const [id,value] of Object.entries(original.forbidden[result.index])) {
        const actor = actors[models.findIndex(m=>m.id===id)];
        verify(actor.getSnapshot().matches(value));
      }
    } else verify(Object.entries(options.forbidden[result.index]).every(([id,s]) => replay.at(-1).states[id] === s));
    return { ...result, replay };
  } catch (error) {
    return { ...result, result: 'UNKNOWN', code: 'REPLAY_MISMATCH', message: error.message, replay };
  } finally {
    for (const actor of actors) actor.stop();
  }
}
module.exports = { proveParallelXState };
