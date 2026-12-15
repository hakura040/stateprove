const { createMachine, assign } = require('xstate');

module.exports = createMachine({
  id: 'Order',
  context: { paid: 0 },
  initial: 'waiting',
  states: {
    waiting: {
      on: {
        FINISH: { target: 'complete', guard: ({ context }) => context.paid >= 3 },
        PAY: {
          guard: ({ context, event }) => context.paid < 3 && event.amount > 0,
          actions: assign({ paid: ({ context, event }) => context.paid + event.amount }),
        },
      },
    },
    complete: { type: 'final' },
  },
});
