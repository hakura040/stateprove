export interface LeanGenerateResult {
  ok: boolean;
  lean?: string;
  code?: string;
  unsupported?: string[];
  [key: string]: unknown;
}

export interface LeanCheckResult {
  ok: boolean;
  code?: string;
  axioms?: string[];
  stderr?: string;
  ms?: number;
  [key: string]: unknown;
}

export function generateLean(source: string, opts?: { name?: string; property?: string; on?: string }): LeanGenerateResult;
export function checkLean(leanText: string, opts?: { lean?: string; timeoutMs?: number }): LeanCheckResult;
export function crossCheckLean(source: string, opts?: { name?: string; events?: unknown[]; depth?: number; max?: number; lean?: string }): Record<string, unknown>;
export function buildIc3Certificate(source: string, invariantText: string, opts?: { name?: string } | string): { lean: string; [key: string]: unknown };
export function certifyIc3(source: string, opts?: { name?: string; invariant?: string; lean?: string; timeoutMs?: number }): Record<string, unknown>;
export function certifyIc3FromInvariant(source: string, invariantText: string, opts?: { name?: string }): string;
export function buildGraphCertificate(source: string, graph: Record<string, unknown>, opts?: Record<string, unknown>): Record<string, unknown>;
export function certifyGraph(source: string, graph: Record<string, unknown>, opts?: Record<string, unknown>): Record<string, unknown>;
export function buildTimedCertificate(source: string, graph: Record<string, unknown>, opts?: Record<string, unknown>): Record<string, unknown>;
export function certifyTimed(source: string, graph: Record<string, unknown>, opts?: Record<string, unknown>): Record<string, unknown>;
export const leanGen: Record<string, (...args: any[]) => any>;
export const leanCertificate: Record<string, (...args: any[]) => any>;
export const leanIc3Certificate: Record<string, (...args: any[]) => any>;
