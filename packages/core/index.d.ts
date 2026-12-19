export type ValueType = 'int' | 'real' | 'bool' | 'duration' | string;

export type ExprAst = Record<string, unknown>;
export type StmtAst = Record<string, unknown>;

export interface TransitionSystemIR {
  name: string;
  initial: string;
  enums: Record<string, { members: string[] } | string[]> | Array<{ name: string; members: string[] }>;
  values: Array<{
    name: string;
    storage: 'var' | 'input' | 'const';
    type: ValueType;
    initial?: { value: number | boolean | string; type?: ValueType } | null;
  }>;
  events: Array<{
    name: string;
    parameters?: Array<{ name: string; type: ValueType }>;
  }>;
  timers: Array<{ name: string; state?: string; owner?: string }>;
  limits: { microsteps: number; evaluations?: number };
  states: Array<{
    name: string;
    parent: string | null;
    leaf: boolean;
    initialChild: string | null;
    entry: StmtAst | null;
    exit: StmtAst | null;
    invariant: ExprAst | null;
  }>;
  transitions: Array<{
    id: string;
    source: string;
    sourceKind: 'state' | 'descendants' | 'any' | 'global';
    trigger: string | { kind: 'auto' | 'timeout'; timer?: string };
    triggerKind: 'event' | 'auto' | 'timeout';
    kind: 'external' | 'internal';
    target: string | null;
    rank: [number, number, number];
    guard: ExprAst | null;
    action: StmtAst | null;
  }>;
}

export interface StepSnapshot {
  leafState: string;
  logicalTime: number;
  variables: Record<string, number | boolean | string>;
  inputs: Record<string, number | boolean | string>;
  timers: Record<string, { running: boolean; remaining: number; deadline?: number }>;
}

export interface StepResult {
  ok: boolean;
  rejected?: boolean;
  code: string;
  message?: string;
  state?: string;
  fired?: string[];
  trace?: Array<{ stateId?: string; leafState?: string }>;
}

export interface StepEngine {
  start(initialInputs?: Record<string, unknown>): StepResult;
  dispatch(event: string, args?: Record<string, unknown>): StepResult;
  setInputs(patch: Record<string, unknown>): StepResult;
  advance(duration: number): StepResult;
  snapshot(): StepSnapshot;
  restore?(snap: StepSnapshot): void;
}

export interface StepEngineFactory {
  createSession(opts?: { fast?: boolean }): StepEngine;
  compilePropertyExpr?(exprText: string, beforeAfter?: boolean): { ast: ExprAst; ins: Array<[string, string]>; before: string[] };
}

export interface StuckReport {
  reason?: string;
  transition?: string;
  clauses?: string[];
  next?: string[];
  [key: string]: unknown;
}

export const PROOF_API_VERSION: 1;
export const IR_VERSION: 1;
export interface ProofEngine {
  readonly id: string;
  readonly apiVersion: typeof PROOF_API_VERSION;
  readonly irVersion: typeof IR_VERSION;
  prove(model: TransitionSystemIR, factory: StepEngineFactory, options: Omit<ProveOptions, 'proofEngine'>): ProveResult;
  proveAsync?(model: TransitionSystemIR, factory: StepEngineFactory, options: Omit<AsyncProveOptions, 'proofEngine'>): Promise<ProveResult>;
  proveProperty?(model: TransitionSystemIR, factory: StepEngineFactory, property: Record<string, unknown>, options: Omit<PropertyOptions, 'proofEngine'>): Record<string, unknown>;
}
export const builtinProofEngine: Readonly<Required<ProofEngine>>;
export interface PropertyOptions {
  proofEngine?: ProofEngine;
  timeoutMs?: number;
  depth?: number;
  base?: ProveResult;
}
export interface ProveOptions {
  proofEngine?: ProofEngine;
  timeoutMs?: number;
  depth?: number;
  solver?: 'own' | 'z3';
  z3?: string;
  /** Try replay-confirmed counterexamples first. Defaults on for v5/DPP with integer event arguments, >=32 IR states or >=16 IR states and >=64 transitions. */
  quickConcrete?: boolean;
  /** Check a repeated DPP event for a first unsafe integer assignment. */
  integerWitness?: boolean;
  /** Disable binary64 witness search and rounded re-certification. */
  binary64?: boolean;
  /** Attempt a second inductive proof with bounded binary64 rounding errors. */
  realInterval?: boolean;
  /** Opt into binary64 interval induction on flat DPP arithmetic models before general recertification. */
  binary64Box?: boolean;
  skipOverflow?: boolean;
  concreteLassoMs?: number;
  disableStallProbe?: boolean;
  onPhase1Proved?: (info: { proofMs: number }) => void;
  candidates?: string[];
  onStuck?: (stuck: StuckReport) => string[] | void;
  ablation?: {
    houdini?: boolean;
    widening?: boolean;
    ice?: boolean;
    accel?: boolean;
    interpolation?: boolean;
    concreteLasso?: boolean;
  };
}

export interface AsyncProveOptions extends Omit<ProveOptions, 'onStuck'> {
  maxOnStuckRounds?: number;
  onStuck?: (stuck: StuckReport, info: { round: number; candidates: readonly string[] }) =>
    string[] | void | Promise<string[] | void>;
}

export interface ProveResult {
  method?: string;
  ms?: number;
  queries?: number;
  predicates?: number;
  onStuckRounds?: number;
  realInterval?: {
    status: 'CERTIFIED_BINARY64' | 'NOT_CERTIFIED' | 'NOT_SUPPORTED';
    method?: 'inductive-box';
    bounds?: Array<{ variable: string; range: [number, number] }>;
    writes?: Array<{ transition: string; variable: string; range: [number, number] }>;
    bound?: string; error?: string; invariant?: string; why?: string; ms: number;
  };
  result: 'PROVED' | 'PROVED_EXACT_REALS' | 'FAILS' | 'UNKNOWN' | 'NOT_SUPPORTED' | 'NOT_CERTIFIED' | 'NOT_CONFIRMED' | 'FAILS_BEYOND_DEPTH';
  model: string;
  proofMs?: number;
  overflow?: {
    lemma?: {kind:'INTEGER_LATTICE'; lo:string; hi:string;
      bounds:Array<{variable:string; start:string; stride:string; min:string; max:string}>} |
      {kind:'INTEGER_BOX'|'INTEGER_INPUTS'; bounds:Array<{variable:string; min:string; max:string}>};
    witness?: {kind:'INDUCTIVE_PATH'|'REPLAYED_PATH'; event:string; firstUnsafeDispatch:string;
      initialInputs?: Record<string,number>;
      /** Repeated operations in order. Timer advances count as operations. */
      steps?: Array<{name:string; input:Record<string,number|boolean>} | {duration:number}>;
      replayedDispatches:number; prefix?:number; period?:number; variable?:string; unsafeValue?:string};
    result: 'NONE' | 'NOT_EXCLUDED' | 'SKIPPED' | 'FOUND';
    atMostOperations?: Record<string, unknown>;
    atMostNotShown?: string;
    /** Mathematical prediction along one repeated event. Only the prefix is replayed. */
    quadraticGrowth?: {
      event: string; counter: string; accumulator: string; increment: string;
      initialCounter: string; initialAccumulator: string;
      firstUnsafeDispatch: string; replayedDispatches: number;
    };
    pendingWrites?: Array<{ variable: string; owner: string; phase: 'action' | 'entry' | 'exit'; delta?: string; firstUnsafeOperand?: string }>;
  };
  replay?: Array<Record<string, unknown>>;
  code?: string;
  message?: string;
  invariant?: string;
  invariantParts?: string[];
  certificate?: Record<string, unknown>;
  stuck?: StuckReport;
  telemetry?: {
    queries: number | null;
    frames: number | null;
    preds: number | null;
    refines: number | null;
    itpUsed: number | null;
  };
}

export function probeConcrete(model: TransitionSystemIR, factory: StepEngineFactory, options: {budgetMs:number; guided?:boolean}): ProveResult;
export function prove(model: TransitionSystemIR, engineFactory: StepEngineFactory, opts?: ProveOptions): ProveResult;
export function proveAsync(model: TransitionSystemIR, engineFactory: StepEngineFactory, opts?: AsyncProveOptions): Promise<ProveResult>;
export function proveProperty(
  model: TransitionSystemIR,
  engineFactory: StepEngineFactory,
  prop: Record<string, unknown>,
  opts?: PropertyOptions
): Record<string, unknown>;
export function encoder(model: TransitionSystemIR, opts?: Record<string, unknown>): Record<string, unknown>;
export function horn(E: Record<string, unknown>, query?: string | null): string;
export function unroll(E: Record<string, unknown>, K: number, badState?: string | null): string;
export function createIRStepEngineFactory(model: TransitionSystemIR): StepEngineFactory;
export function emitLeanCertificate(model: TransitionSystemIR, proveResult: ProveResult): string;
export function choosePortfolioStrategy(hardwareConcurrency?: number, coreLimit?: number): Record<string, unknown>;

export interface ParallelMachine {
  id: string;
  initial: string;
  states: readonly string[];
  events: readonly string[];
  transitions: ReadonlyArray<{ from: string; event: string; to: string }>;
}
export interface ParallelOptions {
  shared?: string | readonly string[];
  maxPairs?: number;
  strategy?: 'auto';
  rotation?: 'auto' | ReadonlyArray<readonly string[]>;
  symmetry?: ReadonlyArray<readonly string[]> | {generators:ReadonlyArray<ReadonlyArray<readonly string[]>>;maxOrbit?:number};
  por?: boolean | 'dpor' | 'stubborn';
  forbidden?: ReadonlyArray<Record<string, string>>;
  checkDeadlock?: boolean;
  maxStates?: number;
  decompose?: boolean;
}
export interface ParallelResult {
  attempts?: Array<{method:'finite'|'ic3'; reason:string; result:ParallelResult['result']; code:string}>;
  symbolic?: { result: string; queries: number; rules: number; ms: number;
    stats?: {initHits:number; primeHits:number; pushes:number; generalizations:number;
      queriesByPhase:Record<string,number>; houdini?:number} };
  contract?: { pairs:number; passes:number; blocked:number; lemmas?:Array<{when:Record<string,string>;allowed:Record<string,string[]>}>; status:'limit'|'excluded'|'inconclusive' };
  detectedRotation?: string[][] | null;
  plan?: Array<{ members: string[]; method: 'product' | 'boundary' | 'por' | 'rotation' | 'rotation+por'; reason: string }>;
  reducedExpansions?: number;
  result: 'PROVED' | 'FAILS' | 'UNKNOWN';
  code: string;
  groups: number;
  retained: number;
  states: number;
  transitions: number;
  localStates: number;
  classes: number;
  trace?: string[];
  index?: number;
}
export function proveParallel(machines: readonly ParallelMachine[], options: ParallelOptions): ParallelResult;
export interface LocalSnapshot { value:string; context: Record<string, boolean | number | string> }
export interface GuardedMachine {
  id:string; events:readonly string[]; initial:LocalSnapshot;
  step(snapshot:LocalSnapshot,event:string): LocalSnapshot | null;
}
export function snapshotKey(snapshot:LocalSnapshot):string;
export function proveGuarded(machines:readonly GuardedMachine[],
  options: ParallelOptions & { maxLocalStates?:number; symbolic?:boolean; portfolio?:boolean; profile?:boolean; optimized?:boolean; maxRules?:number; timeoutMs?:number }): ParallelResult & { snapshots?:string[][] };
export function proveParallelAuto(machines: readonly ParallelMachine[],
  options: ParallelOptions & {timeoutMs?:number; maxRules?:number}): ParallelResult;
export function proveParallelIC3(machines: readonly ParallelMachine[], options: {
  optimized?:boolean;
  profile?:boolean;
  forbidden: ReadonlyArray<Record<string,string>>;
  timeoutMs?:number;
  maxStates?:number;
  maxRules?:number;
}): ParallelResult;

export interface CounterInterval { min?:number; max?:number }
export interface CounterMachine {
  id:string; initial:number;
  transitions: ReadonlyArray<CounterInterval & {event:string; delta:number}>;
}
export function proveParallelCounters(machines:readonly CounterMachine[], options:{
  forbidden: ReadonlyArray<Record<string,CounterInterval>>;
  timeoutMs?:number; maxStates?:number;
}): {
  result:'PROVED'|'FAILS'|'UNKNOWN'; code:string; index?:number;
  trace?:string[]; snapshots?:string[][]; symbolic:NonNullable<ParallelResult['symbolic']>;
};

export type ParallelCertificate =
  | {version:1;result:'PROVED';invariant:string[][]}
  | {version:1;result:'FAILS';trace:string[];code:'FORBIDDEN'|'DEADLOCK';index:number};
export function certifyParallel(machines:readonly ParallelMachine[],
  options:ParallelOptions & {maxCertificateStates?:number}, claim?:ParallelResult):
  {result:'UNKNOWN';code:string} | {result:'PROVED'|'FAILS';code:'CERTIFIED';certificate:ParallelCertificate};
export function checkParallelCertificate(machines:readonly ParallelMachine[], options:ParallelOptions,
  certificate:unknown): {valid:true;result:'PROVED'|'FAILS'} | {valid:false;reason:string};

export function quickBmc(model: TransitionSystemIR, factory: StepEngineFactory, options?: {budgetMs?: number}): ProveResult & {method:'bmc'};

export type CheckStatus = 'PASSED' | 'FAILED' | 'UNAVAILABLE';
export interface CertificateStatus {
  obligations: CheckStatus;
  independent: CheckStatus;
  verified: boolean;
}
export interface ProofAssessment {
  certificateStatus: CertificateStatus;
  /** Strict CI checks, even when the conventional CLI exit code is requested. */
  ci: { passed: boolean; reasons: string[] };
  exitCode: 0 | 1 | 2;
}
export function certificateStatus(report: ProveResult): CertificateStatus;
export function assessProof(report: ProveResult, options?: {strictCi?: boolean}): ProofAssessment;

/** Supplemental integer evidence for flat IR. Deadline is an absolute time in milliseconds. */
export function integerEvidenceIR(model: TransitionSystemIR, options: {deadline:number; search?:boolean}): NonNullable<ProveResult['overflow']> | null;
