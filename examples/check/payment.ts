import { createMachine } from 'xstate-v6';
export const machine = createMachine({
  id: 'payment',
  initial: 'waiting',
  context: { charges: 0 },
  states: {
    waiting: { on: { CONFIRM: ({ context }) => { return { target: 'paid', context: { charges: 1 } }; } } },
    paid: { on: { CONFIRM: ({ context }) => { return { context: { charges: 1 } }; } } }
  }
});
export const invariant = ({ context }: { context: { charges: number } }) => context.charges <= 1;
