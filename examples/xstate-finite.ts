import { setup } from 'xstate';

enum Channel { Card = 'card', Cash = 'cash' }
export default setup({
  types: {} as {
    events: { type: 'PAY'; channel: Channel; confirmed: boolean } |
      { type: 'CANCEL'; reason?: 'timeout' | 'user' };
    context: { currency: 'JPY' | 'USD' };
  },
}).createMachine({
  id: 'checkout',
  initial: 'waiting',
  context: { currency: 'JPY' },
  states: {
    waiting: { on: {
      PAY: { target: 'paid', guard: ({ event }) => event.confirmed },
      CANCEL: 'cancelled',
    } },
    paid: { type: 'final' },
    cancelled: { type: 'final' },
    abandoned: {},
  },
});
