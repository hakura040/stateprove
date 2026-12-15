const { createMachine, sendTo, sendParent } = require('xstate');
const worker = createMachine({
  id: 'worker', initial: 'idle', states: {
    idle: { on: { PING: { target: 'busy', actions: sendParent({ type: 'ACK' }) } } },
    busy: { on: { FINISH: 'done' } },
    done: { type: 'final' },
  },
});
module.exports = createMachine({
  initial: 'active', states: {
    active: {
      invoke: { id: 'job', src: worker, onDone: 'finished' },
      initial: 'waiting', states: {
        waiting: { on: { ACK: 'accepted' } }, accepted: {},
      },
      on: {
        START: { actions: sendTo('job', { type: 'PING' }) },
        STOP: { actions: sendTo('job', { type: 'FINISH' }) },
      },
    },
    finished: { type: 'final' },
  },
});
