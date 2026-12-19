#!/usr/bin/env node
// Validate adapter events and transitions against the distributed definitions.
// Verifies that hand-written adapters name every transition/event of their SML models
// and never reference non-existent transitions or undeclared events.
'use strict';
const fs = require('node:fs');
const path = require('node:path');

const ROOT = path.resolve(__dirname, '..');

const ADAPTERS = [
  {
    file: 'packages/xstate/v6-binding.cjs',
    models: ['DeliveryBinding'],
    mode: 'events',
    sendPattern: /machine\.dispatch\('(\w+)'/g,
  },
  {
    file: 'packages/xstate/v6-dpor.cjs',
    models: ['DeliveryBacktrack'],
    mode: 'events',
    sendPattern: /machine\.dispatch\('(\w+)'/g,
  },
  {
    file: 'packages/xstate/v6-auto.cjs',
    models: ['DeliveryPlan'],
    mode: 'events',
    sendPattern: /machine\.dispatch\('(\w+)'/g,
  },
  {
    file: 'packages/cli/src/project.cjs',
    models: ['ReportReview'],
    mode: 'events',
    sendPattern: /machine\.dispatch\('(\w+)'/g,
  },
  {
    file: 'packages/cli/src/mcp.cjs',
    models: ['McpSession'],
    mode: 'transitions',
    sendPattern: /send\('(\w+)'/g,
  },
  {
    file: 'packages/core/src/orchestrator.cjs',
    models: ['ProveRun'],
    mode: 'events',
    sendPattern: /step\('(\w+)'/g,
  },
  {
    file: 'packages/core/src/worker-portfolio.cjs',
    models: ['WorkerPortfolio'],
    mode: 'transitions',
    sendPattern: /handle\('(\w+)'/g,
  },
  {
    file: 'editors/vscode-stateprove/extension.js',
    models: ['VsCodeVerify'],
    mode: 'transitions',
    sendPattern: /settle\('(\w+)'/g,
  },
  {
    file: 'packages/cli/src/cli-batch.cjs',
    models: ['CliBatchRun'],
    mode: 'transitions',
    sendPattern: /apply\('(\w+)'/g,
  },
  {
    file: 'editors/vscode-stateprove/vscode-preview.cjs',
    models: ['VsCodePreview'],
    mode: 'transitions',
    sendPattern: /handle\('(\w+)'/g,
  },
  {
    file: 'editors/vscode-stateprove/vscode-live-check.cjs',
    models: ['VsCodeLiveCheck'],
    mode: 'transitions',
    sendPattern: /handle\('(\w+)'/g,
  },
];

const generated = new Map();
for (const entry of require('../design/sml/tests/machines.json').models) {
  if (entry.model) continue;
  const source = fs.readFileSync(path.join(ROOT, entry.output),'utf8');
  const rows = [...source.matchAll(/id: "(\w+)", srcKind: .*? on: "(\w+)"/g)];
  if (!rows.length) throw Error('Missing generated transitions for '+entry.name);
  generated.set(entry.name,rows);
}
const transitionsOf = (model) => generated.get(model)?.map(r=>r[1]) ??
  [...fs.readFileSync(path.join(ROOT, 'design/sml/model', model + '.dpp'), 'utf8')
    .matchAll(/^\s*transition (\w+) from/gm)].map((m) => m[1]);

const eventsOf = (model) => generated.get(model)?.map(r=>r[2]) ??
  [...fs.readFileSync(path.join(ROOT, 'design/sml/model', model + '.dpp'), 'utf8')
    .matchAll(/\bevent (\w+)/g)].map((m) => m[1]);

let problems = 0;
for (const entry of ADAPTERS) {
  const src = fs.readFileSync(path.join(ROOT, entry.file), 'utf8');
  const allTransitions = new Set(entry.models.flatMap(transitionsOf));
  const allEvents = new Set(entry.models.flatMap(eventsOf));
  const sent = new Set([...src.matchAll(entry.sendPattern)].map((m) => m[1]));

  let localProblems = 0;
  for (const e of sent) {
    if (!allEvents.has(e)) {
      console.log(`UNKNOWN  ${entry.file}: event '${e}' is not declared in ${entry.models.join(', ')}`);
      localProblems++;
    }
  }
  for (const e of allEvents) {
    if (!sent.has(e)) {
      console.log(`MISSING  ${entry.file}: event '${e}' of ${entry.models.join(', ')} is never dispatched`);
      localProblems++;
    }
  }

  if (entry.mode === 'transitions') {
    const named = new Set([
      ...[...src.matchAll(/case '(\w+)'/g)].map((m) => m[1]),
      ...[...src.matchAll(/fired\.includes\('(\w+)'\)/g)].map((m) => m[1]),
    ]);
    for (const m of entry.models) {
      for (const t of transitionsOf(m)) {
        if (!named.has(t)) {
          console.log(`MISSING  ${entry.file}: transition ${m}.${t} has no case`);
          localProblems++;
        }
      }
    }
    for (const n of named) {
      if (!allTransitions.has(n)) {
        console.log(`UNKNOWN  ${entry.file}: case '${n}' is not a transition of ${entry.models.join(', ')}`);
        localProblems++;
      }
    }
    console.log(`${localProblems ? 'FAIL' : 'ok  '}  ${entry.file}: ${entry.models.join(', ')} (${allTransitions.size} transitions, ${allEvents.size} events)`);
  } else {
    console.log(`${localProblems ? 'FAIL' : 'ok  '}  ${entry.file}: ${entry.models.join(', ')} (${allEvents.size} events)`);
  }
  problems += localProblems;
}

process.exit(problems ? 1 : 0);
