import { prove, proveAsync, TransitionSystemIR, StepEngineFactory, AsyncProveOptions } from '@stateprove/core';
import { proveDppAsync } from '@stateprove/dpp';
import { proveXStateAsync } from '@stateprove/xstate';
declare const model: TransitionSystemIR, factory: StepEngineFactory;
const options: AsyncProveOptions = {
  maxOnStuckRounds: 2,
  onStuck: async (_report, {round, candidates}) => round === 1 ? [...candidates, 'true'] : []
};
proveAsync(model, factory, options);
proveDppAsync('', options);
proveXStateAsync({id:'a',initial:'a',states:{a:{}}}, options);
prove(model, factory, { onStuck: () => ['true'] });
// @ts-expect-error synchronous API cannot await a promise
prove(model, factory, { onStuck: async () => ['true'] });
