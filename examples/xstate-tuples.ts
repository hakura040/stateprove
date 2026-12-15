import { setup } from 'xstate';

type Origin = { source: 'panel' | 'remote' };
type Events =
  | (Origin & { type: 'MOVE'; point: readonly [0 | 1, 0 | 1, ('slow' | 'fast')?] })
  | { type: 'RESET' };

export default setup({ types: {} as { events: Events } }).createMachine({
  id: 'cursor', initial: 'home',
  states: {
    home: { on: { MOVE: {
      guard: ({ event }) => event.source === 'remote' && event.point[2] === 'fast',
      target: 'away'
    } } },
    away: { on: { RESET: 'home' } }
  }
});
