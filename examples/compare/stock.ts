import { createMachine } from 'xstate-v6';
export const machine = createMachine({
  id: 'stock',
  initial: 'open',
  context: { units: 100 },
  states: {
    open: {
      on: {
        TAKE: ({ context }) => {
          if (context.units >= 0) return { context: { units: context.units - 1 } };
          return { context: { units: context.units } };
        }
      }
    }
  }
});
export const invariant = ({ context }: { context: { units: number } }) => context.units >= 0;
