export interface SmtResult {
  status: 'sat' | 'unsat' | 'unknown';
  model?: Map<string, string>;
  unsatCore?: string[];
  proof?: unknown;
  reason?: string;
}

export interface SmtOptions {
  sortedScan?: boolean | "large";
  deadline?: number;
  proof?: boolean;
  maxConflicts?: number;
  maxBranches?: number;
}

export class Unsupported extends Error {
  code?: string;
}
export class Solver {
  constructor(opts?: SmtOptions);
  declare(name: string, sort: string): number;
  parse(text: string): number;
  proofData(): unknown;
  assert(expr: number): void;
  push(): void;
  pop(): void;
  check(assumptions?: number[]): 'sat' | 'unsat' | 'unknown';
  [key: string]: unknown;
}
export function runText(text: string, opts?: SmtOptions): { answers: Array<'sat' | 'unsat' | 'unknown'>; solver: Solver; [key: string]: unknown };
export function sexprs(text: string): unknown[];
export function utvpiSolve(n: number, rows: unknown[]): unknown;
export function enclose(op: string, a: unknown, b?: unknown): unknown;
