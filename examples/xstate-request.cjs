const { createMachine, assign } = require('xstate');

module.exports = createMachine({
  id: 'Request',
  initial: 'loading',
  context: { value: 0 },
  states: {
    loading: {
      invoke: {
        id: 'request',
        src: 'fetchData',
        onDone: {
          target: 'success',
          actions: assign({ value: ({ event }) => event.output }),
        },
        onError: 'failed',
      },
      after: { 200: 'timeout' },
      on: { CANCEL: 'cancelled' },
    },
    timeout: { on: { RETRY: 'loading' } },
    success: { type: 'final' },
    failed: { type: 'final' },
    cancelled: { type: 'final' },
  },
});
