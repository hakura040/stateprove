const { createMachine } = require('xstate');

module.exports = createMachine({
  id: 'Request',
  initial: 'waiting',
  states: {
    waiting: {
      after: { 300: 'expired' },
      on: {
        CANCEL: 'cancelled',
        RETRY: { target: 'waiting', reenter: true },
      },
    },
    expired: { type: 'final' },
    cancelled: { type: 'final' },
  },
});
