import type { AsyncProveOptions, ProveOptions, ProveResult, StepResult, StepSnapshot, StepEngineFactory, TransitionSystemIR } from '@stateprove/core';

export interface XStateConfig {
  id?: string;
  initial?: string;
  type?: 'compound' | 'parallel' | 'final' | 'atomic';
  context?: Record<string, number | boolean | unknown>;
  states?: Record<string, Record<string, unknown>>;
  on?: Record<string, unknown>;
  after?: Record<string | number, unknown>;
  always?: unknown;
  meta?: { invariant?: string; [key: string]: unknown };
  [key: string]: unknown;
}

export function assign(assignment: Record<string, unknown>): { type: 'assign'; assignment: Record<string, unknown> };
export type XStateMachine = { readonly config: object };
export type XStateInput = XStateConfig | XStateMachine;

export interface ActorReplay {
  failed: boolean;
  code?: string;
  message?: string;
  trace: Array<{ step: Record<string, unknown>; result: StepResult; snapshot: StepSnapshot }>;
}

export interface XStateOptions extends ProveOptions {
  eventParameters?: Record<string, readonly string[]>;
  abstractEffects?: boolean;
  useRealActor?: boolean;
  replayOnActor?: boolean;
  xstate?: { createActor: Function; SimulatedClock: Function; fromPromise?: Function };
}

export type XStateResult = ProveResult & { actorReplay?: ActorReplay; abstractResult?: ProveResult };
export function generateActorRegression(model: TransitionSystemIR, report: ProveResult, options?: {runner?: 'node'|'vitest'}): string;
export function runActorRegression(machine: XStateMachine, fixture: {checkArithmetic?: boolean; steps: NonNullable<ProveResult['replay']>; expected?: unknown[]; eventParameters?: XStateOptions['eventParameters']}): void;
export function xstateToIR(input: XStateInput, opts?: XStateOptions): TransitionSystemIR;
export function xstateToDpp(input: XStateInput, opts?: XStateOptions): string;
export function createXStateStepEngineFactory(input: XStateInput, opts?: XStateOptions): StepEngineFactory;
export function proveXState(input: XStateInput, opts?: XStateOptions): XStateResult;
export function proveXStateAsync(input: XStateInput, opts?: Omit<XStateOptions, keyof ProveOptions> & AsyncProveOptions): Promise<XStateResult>;
export function replayOnXStateActor(machine: XStateMachine, steps: NonNullable<ProveResult['replay']>, runtime?: XStateOptions['xstate']): ActorReplay;
export function createXStateActorStepEngineFactory(machine: XStateMachine, M?: TransitionSystemIR, xstateRuntime?: XStateOptions['xstate']): StepEngineFactory;
export class XStateActorStepEngine {
  constructor(machine: XStateMachine, M?: TransitionSystemIR, xstateRuntime?: XStateOptions['xstate']);
  start(initialInputs?: Record<string, unknown>): StepResult;
  dispatch(event: string, args?: Record<string, unknown>): StepResult;
  setInputs(patch: Record<string, unknown>): StepResult;
  advance(duration: number): StepResult;
  snapshot(): StepSnapshot;
}
export function parseExpr(src: string): Record<string, unknown>;

export type ExplorationValue = string | boolean | number | null | ExplorationValue[] |
  { [key: string]: ExplorationValue };
export type InvokeDelay = number | { min: number; max: number };

export interface ExplorationStep {
  output?: unknown;
  history?: Record<string, string[]>;
  advanceMs?: number;
  fired?: string[];
  event: Record<string, unknown> | null;
  value: unknown;
  context: Record<string, ExplorationValue>;
  status: string;
}

export type InvokeOutcomes = Record<string, ReadonlyArray<
  { output: unknown; error?: never; never?: never } |
  { error: unknown; output?: never; never?: never } |
  { never: true; output?: never; error?: never }
>>;

export interface ExplorationCoverage {
  report?: {
    metrics: Record<'states'|'transitions'|'guards'|'events'|'properties',
      { hit: number; total: number; percent: number | null }>;
    nodes: Array<{ id: string; status: 'reached'|'unreached'|'unobserved'|'violation' }>;
    branches: Array<{ source: string; type: string; index: number; destinations: string[];
      guarded: boolean; selected: boolean; tested: boolean; shadowed: boolean }>;
  };
  exhaustive: boolean;
  eventDomain: 'finite';
  eventCount: number;
  eventTypes: string[];
  properties: string[];
  weakFairness: string[];
  strongFairness: string[];
  minEventDelayMs: number;
  waitForInput: boolean;
  timeResolutionMs: number | null;
  asyncBehavior: 'modeled' | 'none' | 'unknown';
  invocations: Array<{ id: string; outcomes: number; mayStall: boolean; delayMs: InvokeDelay | null }>;
  assumptions: string[];
  replay: 'not-run' | 'matched' | 'mismatch' | 'error';
  inconclusiveReason: string | null;
}

export interface ExplorationWarning {
  code: 'UNKNOWN_STATE_REFERENCE' | 'UNREACHABLE_TRIGGER' | 'VACUOUS_PROPERTY' | 'UNUSED_EVENT'
    | 'UNCHECKED_PROPERTY' | 'NEVER_ENABLED_GUARD' | 'SHADOWED_TRANSITION'
    | 'UNREACHABLE_BRANCH' | 'INCOMPLETE_EVENT_DOMAIN';
  field?: string;
  value?: unknown;
}

export type TemporalFormula<S> = string | ((snapshot: S) => boolean)
  | { [K in 'not'|'AX'|'EX'|'AF'|'EF'|'AG'|'EG'|'G'|'F'|'X'|'GF']: { [P in K]: TemporalFormula<S> } }['not'|'AX'|'EX'|'AF'|'EF'|'AG'|'EG'|'G'|'F'|'X'|'GF']
  | { and: TemporalFormula<S>[] } | { or: TemporalFormula<S>[] }
  | { EU: [TemporalFormula<S>, TemporalFormula<S>] } | { AU: [TemporalFormula<S>, TemporalFormula<S>] }
  | { U: [TemporalFormula<S>, TemporalFormula<S>] } | { response: [TemporalFormula<S>, TemporalFormula<S>] };

export interface TransitionAnalysis {
  index: number; elapsedMs: number; trigger: string; from: unknown; to: unknown;
  changes: Array<{ path: string[]; before?: ExplorationValue; after?: ExplorationValue }>;
}
export interface ExplorationResult {
  reduction?: { before: number; after: number; attempts: number };
  analysis?: { code: string; elapsedMs: number; cycleStart?: number;
    lastTransition?: TransitionAnalysis; steps: TransitionAnalysis[] };
  checks?: Record<string, { result: 'HOLDS' | 'FAILS' | 'UNKNOWN'; message?: string }>;
  warnings: ExplorationWarning[];
  coverage: ExplorationCoverage;
  modeledInvocations?: string[];
  stalledInvocations?: string[];
  result: 'EXHAUSTED' | 'FAILS' | 'REACHED' | 'UNKNOWN';
  code: string;
  states: number;
  transitions: number;
  trace?: ExplorationStep[];
  witness?: ExplorationStep[];
  cycleStart?: number;
  zeroTimeCycle?: boolean;
  replays?: Partial<Record<'trace' | 'witness', ReturnType<typeof replayExploration>>>;
  message?: string;
}

export function exploreXState<M extends XStateMachine & { getInitialSnapshot: (...args: any[]) => any }>(
  machine: M,
  options: {
    events: ReadonlyArray<{ type: string; [key: string]: unknown }>;
    input?: unknown;
    properties?: Record<string, TemporalFormula<ReturnType<M['getInitialSnapshot']>>>;
    invariant?: (snapshot: ReturnType<M['getInitialSnapshot']>) => boolean;
    target?: string | Record<string, unknown>;
    checkDeadlock?: boolean;
    checkTermination?: boolean;
    liveness?: { from?: string; to: string; withinMs?: number; weakFairness?: readonly string[]; strongFairness?: readonly string[] };
    minimize?: boolean;
    explain?: boolean;
    replayOnActor?: boolean;
    invokeOutcomes?: InvokeOutcomes;
    invokeDelayMs?: Record<string, InvokeDelay>;
    maxMicrosteps?: number;
    minEventDelayMs?: number;
    waitForInput?: boolean;
    timeStepMs?: number;
    skipIdleTime?: boolean;
    maxStates?: number;
    timeoutMs?: number;
    xstate?: { initialTransition: Function; transition: Function; createActor?: Function; SimulatedClock?: Function; fromPromise?: Function };
  }
): ExplorationResult;

export function replayExploration(
  machine: XStateMachine,
  trace: readonly ExplorationStep[],
  options?: Partial<Parameters<typeof exploreXState>[1]> & {
    expectedCode?: string; cycleStart?: number;
  }
): {
  matched: boolean;
  mismatchAt?: number;
  observed: Array<Pick<ExplorationStep, 'value' | 'context' | 'status' | 'history' | 'output'> & { elapsedMs: number }>;
};

export interface SystemSnapshot {
  logic: number;
  value: unknown;
  status: string;
  context: Record<string, ExplorationValue>;
  history: Record<string, string[]>;
  output?: unknown;
  children: Record<string, SystemSnapshot>;
}
export interface SystemStep extends SystemSnapshot {
  event: Record<string, unknown> | null;
  messages: Array<{ from: string | null; to: string; type: string }>;
}
export function exploreActorSystem(machine: XStateMachine, options: {
  events: ReadonlyArray<{ type: string; [key: string]: unknown }>;
  input?: unknown;
  target?: string | Record<string, unknown>;
  invariant?: (snapshot: SystemSnapshot) => boolean;
  checkDeadlock?: boolean;
  maxMessages?: number;
  maxStates?: number;
  timeoutMs?: number;
  xstate?: XStateOptions['xstate'];
}): Pick<ExplorationResult, 'result' | 'code' | 'states' | 'transitions' | 'message' | 'warnings'> & {
  trace?: SystemStep[];
  witness?: SystemStep[];
  coverage: { exhaustive: boolean; eventTypes: string[]; assumptions: string[] };
};

export interface MailboxState {
  actors: Record<string, Omit<SystemSnapshot, 'logic' | 'children'>>;
  messages: Array<{ from: string; to: string; event: { type: string; [key: string]: unknown }; wait: number; copied: boolean }>;
}
export type MailboxStep = Omit<ExplorationStep, 'context'> & { context: MailboxState };
export function exploreMailboxes(machines: Record<string, XStateMachine>, options: {
  inputs?: Array<{ to: string; event: { type: string; [key: string]: unknown } }>;
  invariant?: (s: MailboxState) => boolean;
  target?: (s: MailboxState) => boolean;
  eventually?: (s: MailboxState) => boolean;
  checkDeadlock?: boolean;
  capacity?: number; order?: 'fifo' | 'any'; delaySteps?: number;
  loss?: boolean; duplicate?: boolean; maxStates?: number; timeoutMs?: number;
}): Pick<ExplorationResult, 'result' | 'code' | 'states' | 'transitions' | 'message' | 'cycleStart'> & {
  trace?: MailboxStep[]; witness?: MailboxStep[];
  coverage: { exhaustive: boolean; capacity: number; order: string; delaySteps: number; loss: boolean; duplicate: boolean };
};

export function minimizeCounterexample<M extends XStateMachine & { getInitialSnapshot: (...args: any[]) => any }>(
  machine: M, result: ExplorationResult, options: Parameters<typeof exploreXState<M>>[1]
): ExplorationResult;

type AsyncMachine = XStateMachine & { root: unknown; getInitialSnapshot: (...args: any[]) => any };
type AsyncOptions<M extends AsyncMachine> = Parameters<typeof exploreXState<M>>[1];
export interface AsyncModel {
  services: Array<{ id: string; src: string; state: string; onDone: boolean; onError: boolean }>;
  unresolved: Array<{ id?: string; state: string; reason: string }>;
  generated: string[];
  assumptions: string[];
  timers: number[];
}
export function inferAsyncModel<M extends AsyncMachine>(
  machine: M, overrides?: Partial<AsyncOptions<M>>
): AsyncModel & { options: AsyncOptions<M> };
export function exploreAsync<M extends AsyncMachine>(
  machine: M, overrides?: Partial<AsyncOptions<M>>
): ExplorationResult & { asyncModel: AsyncModel; modeledVerdict?: Pick<ExplorationResult, 'result' | 'code'> };

export type HierarchicalValue = string | { [region:string]: HierarchicalValue };
export type ParallelXStateOptions = import('@stateprove/core').ParallelOptions & {
  guarded?:boolean; maxLocalStates?:number; symbolic?:boolean; portfolio?:boolean;
  optimized?:boolean; profile?:boolean; timeoutMs?:number; maxRules?:number;
};
export function proveParallelXState(machines: readonly XStateMachine[],
  options: Omit<ParallelXStateOptions,'forbidden'> & {
    hierarchical:true; maxMicrosteps?:number;
    forbidden?:ReadonlyArray<Record<string,HierarchicalValue>>;
  }): import('@stateprove/core').ParallelResult & {
    replay?: Array<{event:string|null; states:Record<string,HierarchicalValue>;
      contexts:Record<string,Record<string,unknown>>}>;
    message?:string;
  };
export function proveParallelXState(machines: readonly XStateMachine[],
  options: ParallelXStateOptions & { hierarchical?:false }): import('@stateprove/core').ParallelResult & {
    replay?: Array<{ event: string | null; states: Record<string,string> }>;
    message?: string;
  };

export interface NetworkParticipant {
  invokeDelayMs?:Record<string,InvokeDelay>;
  minEventDelayMs?:number;
  id:string;
  machine:XStateMachine;
  events:ReadonlyArray<{type:string;[key:string]:unknown}>;
  input?:unknown;
  actorSystem?:boolean;
  invokeOutcomes?:InvokeOutcomes;
  maxMessages?:number;
  maxMicrosteps?:number;
}
export type NetworkSnapshot = Omit<SystemSnapshot,'logic'|'children'> & {
  logic?:number; children?:Record<string,SystemSnapshot>;
};
export type NetworkPattern = Record<string, HierarchicalValue | ((snapshot:NetworkSnapshot)=>boolean)>;
export interface NetworkOptions {
  timeStepMs?:number;
  forbidden:readonly NetworkPattern[];
  engine?:'ic3'|'finite'|'auto';
  timeoutMs?:number; maxStates?:number; maxLocalStates?:number; maxRules?:number;
}
export interface NetworkLivenessOptions {
  liveness:{from?:NetworkPattern;to:NetworkPattern;weakFairness?:readonly string[];strongFairness?:readonly string[]};
  engine?:'finite'; maxLocalStates?:number; maxStates?:number; timeoutMs?:number; timeStepMs?:number;
  forbidden?:never;
}
export interface NetworkResult {
  cycleStart?:number; triggered?:boolean; states?:number; transitions?:number;
  elapsedMs?:number[];
  result:'PROVED'|'FAILS'|'UNKNOWN'; code:string; localStates:number;
  message?:string; index?:number; trace?:string[];
  symbolic?:import('@stateprove/core').ParallelResult['symbolic'];
  replay?:Array<Record<string,NetworkSnapshot & {
    action:null | {event:Record<string,unknown>|null;advanceMs?:number;fired?:string[];messages?:SystemStep['messages']};
  }>>;
}
export function proveXStateNetwork(parts:readonly NetworkParticipant[], options:NetworkOptions | NetworkLivenessOptions):NetworkResult;

export function exploreDeadlineRaces<M extends AsyncMachine>(
  machine: M, options: AsyncOptions<M>, sweep: {ids:string[];deadlineMs:number;maxScenarios?:number;includeStalls?:boolean}
): {result:'FAILS'|'EXHAUSTED'|'UNKNOWN';total:number;violations:number;scope:'sampled-deadline-grid';
    scenarios:Array<{delays:Record<string,number|null>;report:ExplorationResult}>};
