import { setup, fromPromise } from 'xstate';
export default setup({
  types: {} as { events: { type: 'CANCEL' } | { type: 'RETRY' } },
  actors: { fetchData: fromPromise(async () => 42) },
}).createMachine({
  id: 'request', initial: 'loading',
  states: {
    loading: {
      invoke: { src: 'fetchData', onDone: 'success', onError: 'failed' },
      after: { 200: 'timeout' },
      on: { CANCEL: 'cancelled' },
    },
    timeout: { on: { RETRY: 'loading' } },
    success: { type: 'final' },
    failed: { type: 'final' },
    cancelled: { type: 'final' },
  },
});
