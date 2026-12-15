'use strict';
const { createActor, SimulatedClock } = require('xstate');
const machine = require('./machine.cjs');
const { events } = require('./machine.json');

function session(cardValid = true) {
  const clock = new SimulatedClock();
  const actor = createActor(machine, { input: { cardValid }, clock }).start();
  return {
    snapshot: () => actor.getSnapshot(),
    stop: () => actor.stop(),
    apply(command) {
      if (Number.isSafeInteger(command) && command > 0) clock.increment(command);
      else if (events.some(e => e.type === command)) actor.send({ type: command });
      else throw new TypeError('Unknown checkout command: ' + command);
      return actor.getSnapshot();
    },
  };
}
module.exports = { session };

if (require.main === module) {
  const app = session();
  try {
    for (const arg of process.argv.slice(2)) {
      const { value, context, status } = app.apply(/^\d+$/.test(arg) ? Number(arg) : arg);
      console.log(JSON.stringify({ command: arg, value, status, ...context }));
    }
  } finally { app.stop(); }
}
