import type { AsyncProveOptions, PropertyOptions, ProveOptions, ProveResult, StepEngine, StepEngineFactory, TransitionSystemIR } from '@stateprove/core';

export function compileDpp(source: string, opts?: { file?: string }): { ok: boolean; compilation: unknown; diagnostics: unknown[] };
export function modelOf(source: string, opts?: { file?: string }): TransitionSystemIR;
export function propertyAst(source: string, text: string, beforeAfter?: boolean): { ast: Record<string, unknown>; ins: Array<[string, string]>; before: string[] };
export function buildDiagramLayout(source: string, opts?: { file?: string }): { ok: boolean; layout?: unknown; diagnostics?: unknown[] };
export function createV53StepEngineFactory(source: string, opts?: { file?: string }): StepEngineFactory;
export function proveDpp(source: string, opts?: ProveOptions & { file?: string }): ProveResult;
export function proveDppAsync(source: string, opts?: AsyncProveOptions & { file?: string }): Promise<ProveResult>;
export function proveDppProperty(source: string, prop: Record<string, unknown>, opts?: PropertyOptions): Record<string, unknown>;
export function exportDppChc(source: string, opts?: { file?: string }): string;
export function exportDppSmt2(source: string, opts?: { depth?: number; file?: string }): string;
export const SAMPLES: Record<string, string>;
export class V53StepEngine implements StepEngine {
  start(initialInputs?: Record<string, unknown>): any;
  dispatch(event: string, args?: Record<string, unknown>): any;
  setInputs(patch: Record<string, unknown>): any;
  advance(duration: number): any;
  snapshot(): any;
  restore(snap: any): void;
}

export interface BridgeOptions {
  strict?: boolean;
  onWarning?: (message: string) => void;
  file?: string;
}
export function dppToMermaid(source: string | TransitionSystemIR, options?: BridgeOptions): string;
export function dppToXState(source: string | TransitionSystemIR, options?: BridgeOptions): string;
export function mermaidToDpp(source: string, options?: BridgeOptions & {modelName?: string}): string;
export function dppToSvg(source: string, opts?: { file?: string; highlightState?: string }): string;
export function scxmlToDpp(xmlText: string, opts?: { modelName?: string }): string;
export function formatDpp(source: string, opts?: { indentSize?: number; check?: boolean }): string;
export function diagnoseDpp(source: string, opts?: { file?: string }): { ok: boolean; diagnostics: unknown[]; autoFix?: { fixes: number; compilesAfter: boolean; needsDecision?: boolean } };
export function fixDpp(source: string, opts?: { all?: boolean; file?: string }): { ok: boolean; changed: boolean; source: string; applied: unknown[]; remaining: unknown[]; needsDecision?: boolean };
export function didYouMean(word: string, candidates: readonly string[]): string | null;
export function suggestCliFlag(flag: string, knownFlags: readonly string[]): string | null;
export function generateVitestFromReplay(opts?: { modelName?: string; filePath?: string; replay?: Array<Record<string, unknown>>; code?: string; kind?: 'dpp' | 'xstate' }): string;
export const V53: Record<string, unknown>;
