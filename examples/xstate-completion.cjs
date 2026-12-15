const { createMachine } = require('xstate');

module.exports = createMachine({
  id: 'Onboarding',
  initial: 'checks',
  states: {
    checks: {
      type: 'parallel',
      states: {
        consent: {
          initial: 'waiting',
          states: {
            waiting: { on: { ACCEPT: 'accepted' } },
            accepted: { type: 'final' },
          },
        },
        review: {
          initial: 'waiting',
          states: {
            waiting: { after: { 100: 'reviewed' } },
            reviewed: { type: 'final' },
          },
        },
      },
      onDone: 'approved',
    },
    approved: { always: 'complete' },
    complete: { type: 'final' },
  },
});
