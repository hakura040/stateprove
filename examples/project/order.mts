import { setup, assign } from 'xstate';
import { enough } from '@app/rules';
export default setup({
  types: {} as { events: { type: 'PAY'; amount: 20 | 25 }; context: { paid: number } },
  guards: { sufficient: () => false },
}).createMachine({
  initial: 'wait', context: { paid: 0 },
  states: {
    wait: { on: { PAY: { guard: 'sufficient', target: 'paid',
      actions: assign({ paid: ({ event }) => event.amount }) } } },
    paid: { type: 'final' },
  },
}).provide({ guards: { sufficient: ({ event }) => enough(event.amount) } });
