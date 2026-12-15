import { createMachine } from 'xstate-v6';
export const machine = createMachine({
  id: 'charge', initial: 'open', context: { charges: 0 },
  states: { open: { on: {
    CONFIRM: ({ context }) => {
      return { context: { charges: context.charges + 1 } };
    }
  } } }
});
export const invariant = ({ context }) => context.charges <= 1;
