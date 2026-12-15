import { setup, assign } from 'xstate';

export default setup({
  types: {} as {
    events: { type: 'PAY'; amount: number } | { type: 'CANCEL' };
    context: { paid: number };
  },
}).createMachine({
  initial: 'pending',
  context: { paid: 0 },
  states: {
    pending: { on: {
      PAY: { target: 'paid', guard: ({ event }) => event.amount > 0,
        actions: assign({ paid: ({ event }) => event.amount }) },
      CANCEL: 'cancelled',
    } },
    paid: { type: 'final' },
    cancelled: { type: 'final' },
  },
});
