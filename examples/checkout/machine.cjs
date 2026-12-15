'use strict';
const { createMachine, assign } = require('xstate');

// Offline checkout. The caller supplies the gateway outcome. No payment API.
module.exports = createMachine({
  id: 'Checkout', initial: 'Cart',
  context: ({ input }) => ({
    cardValid: input?.cardValid ?? true, attempts: 0, chargeCount: 0, charged: false,
  }),
  states: {
    Cart: { on: {
      SUBMIT: { guard: ({ context }) => context.cardValid && context.attempts < 3,
        target: 'Authorizing', actions: assign({ attempts: ({ context }) => context.attempts + 1 }) },
      CANCEL: 'Failed',
    } },
    Authorizing: {
      after: { 5000: 'Failed' },
      on: {
        GATEWAY_OK: { target: 'Paid', actions: assign({
          charged: true, chargeCount: ({ context }) => context.chargeCount + 1,
        }) },
        GATEWAY_FAIL: [
          { guard: ({ context }) => context.attempts < 3, target: 'Cart' },
          { target: 'Failed' },
        ],
      },
    },
    Paid: { on: { REFUND: { target: 'Refunded', actions: assign({ charged: false }) } } },
    Failed: { type: 'final' },
    Refunded: { type: 'final' },
  },
});
