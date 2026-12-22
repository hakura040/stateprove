'use strict';
// @stateprove/cli — CLI runner for .dpp and XState v5 formal verification + Lean 4 generation & certification.
const fs = require('node:fs');
const path = require('node:path');
const core = require('@stateprove/core');
const dpp = require('@stateprove/dpp');
const dppLean = require('@stateprove/dpp/lean');
const xstate = require('@stateprove/xstate');
const { startMcpServer } = require('./mcp.cjs');
const { version: CLI_VERSION } = require('../package.json');

const displayMessage = require('./display-message.cjs');
const HELP = `Usage: stateprove <file.dpp | file.json | file.cjs> [options]
       stateprove ci-diff <directory> [trusted-baseline.json]
       stateprove init [directory] [--typed]
       stateprove doctor [v5|v6] [--json]
       stateprove compare <baseline.json> <current.json>
       stateprove check <file.dpp> [--json]
       stateprove fix <file.dpp> [--all] [--write] [--json]
       stateprove fmt <file.dpp> [--write]
       stateprove ts <model.ts|model.ts.txt> [--json]                 (unbounded symbolic proof for TypeScript models)
       stateprove verify <file.ts|dir> [--strict-ci]          (finite typed exploration for XState TypeScript)
       stateprove inspect <directory>           (scan TypeScript without executing it)
       stateprove xstate <trusted.cjs> [--actor]                 (XState v5/v6 finite exploration)
       stateprove xstate <model.json> --prove                    (symbolic proof for supported v5 JSON)
       stateprove xstate <model.ts> --prove [--actor]             (symbolic proof for supported v6 TypeScript)
       stateprove v6 <trusted.cjs> [--actor] [--initial-only]              (explore XState v6 project config)
       stateprove infer-async <machine.cjs|ts>  (infer async invoke/timer exploration options)
       stateprove verify-trace <machine> <trace.json>

Options:
  Trust only reviewed projects for verify and v6. Both execute code. Use ts for static analysis.
  --lang <en|ja>       Display language (or STATEPROVE_LANG)
  --timeout <ms>       Verification timeout in milliseconds, or with a unit: 8s, 2min (default: 120000)
  --depth <n>          BMC / unroll depth (default: 30)
  --solver <own|z3>    SMT solver backend (default: own)
  --skip-overflow      Skip Phase 2 (53-bit safe integer overflow analysis)
  --property <expr>    Verify an invariant property expression
  --json               Output full result as JSON
  --json-trace         Output JSONL telemetry/trace record
  --sarif              Output SARIF 2.1.0 report for CI / GitHub Actions
  --junit              Output JUnit XML report for CI systems
  --emit-node-test     Generate a node:test regression from a DPP or XState v5 counterexample
  --emit-vitest        Generate Vitest/Jest regression test from counterexample
  --to-mermaid         Convert .dpp model to Mermaid stateDiagram-v2
  --to-xstate          Convert .dpp model to XState v5 JavaScript module
  --to-svg             Render .dpp model as standalone SVG statechart diagram
  --from-mermaid       Convert Mermaid stateDiagram-v2 (.mmd/.md) to .dpp 1.0
  --from-scxml         Convert W3C SCXML (.scxml/.xml) to .dpp 1.0
  --to-dpp             Convert XState v5 config (.json/.cjs) to .dpp 1.0
  --abstract           Report abstractResult only (overall UNKNOWN)
  --trace-bundle       Export a failing --explore trace with its options and SHA-256 checksums
  --trace-html         Print an interactive HTML timeline instead of exploration JSON
  --actor-system       Run trusted synchronous XState actors with --explore
  --explore FILE       Explore a .cjs or .ts XState machine using finite JSON event options (JSON output)
  --all                With "fix", also apply heuristic typo/guess repairs
  --write, -w          Write formatted or fixed .dpp output back in place
  --escalate-z3        Auto-escalate to external Z3 CLI only if pure-JS returns UNKNOWN
  --export-chc         Export model as Constrained Horn Clauses (SMT-LIB2)
  --export-smt2        Export bounded unrolling as SMT-LIB2
  --explain            Replay DPP failure and suggest where to inspect
  --strict-ci          Require proof and certificate for DPP, reject unchecked candidates for verify
  --verify-cert        Print independent certificate verification status
  --lean-gen           Generate Lean 4 V53 operational semantics model (.dpp only)
  --emit-lean          Emit full Lean 4 IC3 proof certificate (init_ok, inv_reach, no_error)
  --certify-lean       Generate and independently verify Lean 4 certificate using Lean 4 CLI
  --lean-out <path>    Write generated Lean 4 code/certificate to a file
  --lean-bin <path>    Path to Lean 4 executable (default: lean)
  --ablation <flags>   Comma-separated toggles: no-ice,no-widen,no-interp,no-accel
  --mcp                Start stdio MCP server for AI coding agents
  -v, --version        Show CLI version
  -h, --help           Show this help message
`;

const { certificateStatus } = require('./certificate-status.cjs');
const KNOWN_FLAGS = [
  '--lang',   '--timeout', '--depth', '--solver', '--skip-overflow', '--property',
  '--json', '--json-trace', '--sarif', '--junit', '--emit-vitest', '--emit-node-test',
  '--to-mermaid', '--to-xstate', '--to-svg', '--from-mermaid', '--from-scxml',
  '--to-dpp', '--abstract', '--trace-bundle', '--trace-html', '--actor-system', '--explore', '--all', '--write', '--stdin', '--escalate-z3',
  '--export-chc', '--export-smt2', '--strict-ci','--explain', '--verify-cert', '--lean-gen',
  '--emit-lean', '--certify-lean', '--lean-out', '--lean-bin',
  '--ablation', '--mcp', '--version', '--help',
];
const KNOWN_SUBCOMMANDS = ['check', 'fix', 'fmt'];
const ALL_SUBCOMMANDS = ['check', 'fix', 'fmt', 'ts', 'verify', 'inspect', 'xstate', 'v6', 'infer-async', 'verify-trace', 'ci-diff', 'init', 'doctor', 'compare'];

const { parseArgs } = require('./options.cjs');
const { toSarif, toJunitXml, writeProjectReports } = require('./reports.cjs');
const { assessProof } = core;

function formatKv(obj) {
  if (!obj || typeof obj !== 'object') return '';
  return Object.entries(obj).map(([k, v]) => `${k}=${JSON.stringify(v)}`).join(', ');
}

function formatReplayStep(step) {
  if (!step || typeof step !== 'object') return String(step);
  const code = step.code || (step.ok === false ? 'ERROR' : 'OK');
  if (step.op === 'start') {
    const ins = formatKv(step.inputs);
    return `start(${ins}) -> ${code}`;
  }
  if (step.op === 'dispatch') {
    const args = formatKv(step.args);
    const ins = formatKv(step.inputs);
    return `dispatch(${step.event}${args ? ', ' + args : ''})${ins ? ' [' + ins + ']' : ''} -> ${code}`;
  }
  if (step.op === 'setInputs') {
    return `setInputs(${formatKv(step.inputs)}) -> ${code}`;
  }
  if (step.op === 'advance') {
    return `advance(${step.d}ms) -> ${code}`;
  }
  return JSON.stringify(step);
}

function formatHuman(res, verifyCert, isDpp, opts) {
  const lang = opts?.lang;
  const ja = lang === 'ja';
  const lines = [];
  lines.push(`[Stateprove] ${res.model || 'Model'}: ${res.result}${res.proofMs !== undefined ? ` (${res.proofMs} ms)` : ''}`);
  if (res.overflow) {
    lines.push(`  ${ja?'53ビット整数オーバーフロー':'53-bit overflow'}: ${res.overflow.result}`);
    if (['INTEGER_LATTICE','INTEGER_BOX','INTEGER_INPUTS'].includes(res.overflow.lemma?.kind)) {
      lines.push(ja?'  整数範囲の帰納証明':'  Inductive integer bounds');
      for (const b of res.overflow.lemma.bounds) lines.push('    '+b.variable+' ∈ ['+b.min+', '+b.max+']');
    }
    const path = res.overflow.witness;
    if (res.result==='PROVED' && res.overflow.result==='FOUND')
      lines.push(ja?'  数学上の性質は成立しますが、実行時に安全整数範囲を超えます。':
        '  The mathematical property holds, but execution exceeds the safe integer range.');
    if (path?.initialInputs && Object.keys(path.initialInputs).length) lines.push((ja?'  初期入力 ':'  Initial inputs ')+JSON.stringify(path.initialInputs));
    if (path?.steps && (path.prefix>0 || path.initialInputs)) lines.push(ja
      ? '  '+path.event+' で最初の安全範囲外: '+path.firstUnsafeDispatch+' 回目（再生 '+path.replayedDispatches+' 回、'+path.kind+'）'
      : '  First unsafe operation on '+path.event+': '+path.firstUnsafeDispatch+' ('+path.kind+', replayed '+path.replayedDispatches+')');
    else if (path) lines.push(ja
      ? '  '+path.event+' の反復で最初の安全範囲外: '+path.firstUnsafeDispatch+' 回目（再生 '+path.replayedDispatches+' 回、'+path.kind+'）'
      : '  First unsafe dispatch on repeated '+path.event+': '+path.firstUnsafeDispatch+' ('+path.kind+', replayed '+path.replayedDispatches+')');
    for (const w of res.overflow.pendingWrites || []) {
      const boundary = w.delta ? `${ja?'、安全範囲外となる条件: オペランド':', unsafe if operand'} ${Number(w.delta)>0 ? '>=' : '<='} ${w.firstUnsafeOperand}` : '';
      lines.push(ja ? `  上下限未確定: ${w.variable} (${w.owner}.${w.phase})${boundary}（到達可能性は未確認）` : `  Bound unresolved: ${w.variable} at ${w.owner}.${w.phase}${boundary} (reachability unknown)`);
    }
  }
  if (res.code) lines.push(`  ${ja?'診断コード':'Code'}: ${res.code}${res.message ? ' — ' + displayMessage(res.message,lang) : ''}`);
  if (Array.isArray(res.replay) && res.replay.length) {
    lines.push(ja ? `  反例の再生（${res.replay.length}手）` : `  Confirmed replay (${res.replay.length} steps):`);
    res.replay.forEach((step, idx) => {
      lines.push(`    ${idx + 1}. ${formatReplayStep(step)}`);
    });
  }
  if (res.result === 'NOT_SUPPORTED' && !isDpp && opts && !opts.abstractEffects) {
    lines.push(ja ? '  ヒント: --abstract で非同期処理と副作用を抽象化して再実行できます。' : `  Hint: Re-run with --abstract to abstract async invoke/side-effects into pure control flow.`);
  }
  if (res.explanation) {
    const x = res.explanation;
    lines.push((ja ? `  手順 ${x.step} の直前: ` : `  Step ${x.step} before: `) + JSON.stringify(x.before), '  ' + displayMessage(x.suggestion,lang));
  } else if (res.result === 'FAILS' && isDpp && !(opts && opts.property)) {
    lines.push(ja ? '  ヒント: --explain を付けると違反直前の状態・変数値と修正ポイントを表示します。' : '  Hint: Re-run with --explain to inspect variables before failure and suggested fixes.');
  }
  if (verifyCert) {
    const { obligations, independent, verified } = certificateStatus(res);
    lines.push(ja ? `  証明義務: ${obligations}、独立検査: ${independent}、検証済み: ${verified}` : `  Recorded certificate: ${obligations}, independent checks: ${independent}, verified: ${verified}`);
  }
  return lines.join('\n');
}

function writeLeanOut(leanText, opts, io) {
  if (opts.leanOut) {
    fs.writeFileSync(path.resolve(opts.leanOut), leanText, 'utf8');
  }
  io.stdout.write(leanText);
}

function formatDiagnosticsHuman(fileLabel, diagRes, lang) {
  const ja = lang === "ja";
  const lines = [];
  for (const d of (diagRes.diagnostics || [])) {
    lines.push(`${fileLabel}:${d.line}:${d.column} [${d.code}] ${displayMessage(d.message,lang)}`);
    if (d.excerpt) {
      lines.push(`  ${d.excerpt}`);
      if (d.pointer) lines.push(`  ${d.pointer}`);
    }
    if (d.didYouMean) lines.push(`  -> ${ja?'候補':'Did you mean'}: ${d.didYouMean}`);
    if (d.fix) lines.push(`  -> ${ja?'ヒント':'Hint'}: ${displayMessage(d.fix,lang)}`);
    if (d.patch && d.patch.after) lines.push(`  -> ${ja?'修正案':'Suggested patch'} (${displayMessage(d.patch.why,lang)}): ${d.patch.after}`);
  }
  if (diagRes.autoFix && diagRes.autoFix.fixes > 0) {
    lines.push(ja ? `自動修正可能（${diagRes.autoFix.fixes}件）: stateprove fix ${fileLabel} --write` : `Auto-fix available (${diagRes.autoFix.fixes} fix(es)${diagRes.autoFix.compilesAfter ? ', compiles cleanly after fix' : ''}). Run: stateprove fix ${fileLabel} --write`);
  }
  return lines.join('\n') + '\n';
}

function runCli(argv, io = { stdout: process.stdout, stderr: process.stderr }) {
  let lang = process.env.STATEPROVE_LANG;
  const at = argv.indexOf('--lang');
  if (at >= 0) {
    lang = argv[at+1];
    argv = [...argv.slice(0,at),...argv.slice(at+2)];
    if (argv.includes('--lang') || !['ja','en'].includes(lang)) {
      io.stderr.write('Use --lang en or --lang ja / --lang en または --lang ja を指定してください。\n');
      return 2;
    }
  }
  if (!['ja','en'].includes(lang)) lang = undefined;
  const ja = lang === 'ja';
  if (argv[0] === 'ci-diff') return require('./incremental.cjs').incremental(argv.slice(1),io,runCli);
  if (argv[0] === 'xstate') return require('./xstate-command.cjs').runXState(argv.slice(1), io, {toSarif,toJunitXml,ja});
  if (['init','doctor','compare'].includes(argv[0])) return require('./project.cjs').runProject(argv,io,ja);
  if (['ts','v6'].includes(argv[0]) && argv.some(a=>a==='--help'||a==='-h')) {
    const ts=argv[0]==='ts';
    io.stdout.write((ts?'stateprove ts <model.ts|model.ts.txt> [--json]':'stateprove v6 <trusted.cjs> [--actor] [--json|--sarif|--junit] [--initial-only]')+'\n'+
      (ts?(ja?'静的解析。machine と invariant を名前付きでエクスポートします。':'Static analysis of named machine and invariant exports.'):
        (ja?'信頼できる設定だけを実行してください。初期状態だけを調べる場合は --initial-only を指定します。':'Run trusted configurations only. Use --initial-only for a zero-transition check.'))+'\n');
    return 0;
  }
  if (argv[0] === "ts") return require("./typescript.cjs").runTypeScript(argv.slice(1),io,ja);
  if (argv[0] === "v6") return require("./v6.cjs").runV6(argv.slice(1),io,{toSarif,toJunitXml,ja});
  if (argv[0] === 'inspect') {
    try {
      if (argv.length !== 2 || !fs.statSync(argv[1]).isDirectory()) throw new Error('Expected a project directory');
      const report = require('./verify-typed.cjs').inspectDirectory(path.resolve(argv[1]));
      io.stdout.write(JSON.stringify(report, null, 2) + '\n');
      return report.candidates.length ? 0 : 2;
    } catch (error) { io.stderr.write(error.message + '\n'); return 2; }
  }
  if (argv[0] === 'infer-async') {
    try {
      if (argv.length !== 2 || !/\.(m?ts|cjs)$/.test(argv[1])) throw new Error('Expected a machine file');
      const file = path.resolve(argv[1]);
      const inferred = {};
      const machine = file.endsWith('.cjs') ? require(file)
        : require('./typed-machine.cjs').loadTypedMachine(file, undefined, inferred);
      const proposal = require('@stateprove/xstate').inferAsyncModel(machine, { events: inferred.events });
      if (inferred.finite === false) proposal.assumptions.push('sampled-event-fields');
      io.stdout.write(JSON.stringify(proposal, null, 2) + '\n');
      return proposal.unresolved.length ? 2 : 0;
    } catch (error) { io.stderr.write(error.message + '\n'); return 2; }
  }
  if (argv[0] === 'verify-trace') {
    try {
      if (argv.length !== 3 || !/\.(m?ts|cjs)$/.test(argv[1])) throw new Error('Expected machine and trace file');
      return require('./trace-bundle.cjs').verifyTrace(path.resolve(argv[1]), argv[2], io);
    } catch (error) { io.stderr.write(error.message + '\n'); return 2; }
  }
  const opts = parseArgs(argv);
  opts.lang = lang;
  if (argv.includes('--strict-ci')) {
    const allowed = opts.verifyTyped
      ? ['--strict-ci','--json','--sarif','--junit','--property','--timeout']
      : ['--strict-ci','--explain','--json','--json-trace','--junit','--sarif','--verify-cert','--timeout','--depth','--skip-overflow'];
    if (!opts.strictCi || !opts.file || opts.check || opts.fix || opts.fmt ||
        argv.some(a=>a.startsWith('-') && !allowed.includes(a))) {
      io.stderr.write(ja?'--strict-ci は静的モデルまたは verify と対応する出力形式を指定してください。\n':'--strict-ci requires a static model or verify with supported report options.\n');
      return 2;
    }
  }
  if (opts.badValues.length) {
    for (const bad of opts.badValues) io.stderr.write(`Error: ${bad}\n`);
    return 2;
  }
  if (opts.unknownFlags.length) {
    for (const bad of opts.unknownFlags) {
      const sug = dpp.suggestCliFlag(bad, KNOWN_FLAGS);
      io.stderr.write(ja ? `不明なオプション "${bad}"${sug ? `（候補 ${sug}）` : ""}\n` : `Error: unknown option "${bad}"${sug ? `. Did you mean "${sug}"?` : ''}\n`);
    }
    return 2;
  }
  if (opts.version) {
    io.stdout.write(`@stateprove/cli ${CLI_VERSION}\n`);
    return 0;
  }
  if (opts.mcp) {
    startMcpServer(lang);
    return undefined; // the server runs until stdin closes (bin/stateprove.cjs exits only on a code)
  }
  if (opts.help || (!opts.file && !opts.stdin && argv.length === 0)) {
    io.stdout.write(ja ? HELP.split('Options:')[0].replace('Usage:', '使い方').replace(
      '(scan TypeScript without executing it)', '（TypeScript を実行せずに解析）') + require('./help-ja.cjs') : HELP);
    return opts.help ? 0 : 2;
  }
  if (!opts.file && !opts.stdin) {
    io.stderr.write(ja
      ? 'エラー: 入力ファイルが指定されていません。ファイルパスまたは --stdin を指定してください（使い方: stateprove --help）。\n'
      : 'Error: missing input file. Pass a file path or --stdin (run "stateprove --help" for usage).\n');
    return 2;
  }
  if (opts.stdin && (opts.check || opts.fmt || opts.fix)) {
    const src = io.stdinText !== undefined ? io.stdinText : fs.readFileSync(0, 'utf8');
    const label = opts.file || '<stdin>';
    if (opts.check) {
      const diag = dpp.diagnoseDpp(src, { file: label });
      if (opts.json) io.stdout.write(JSON.stringify(diag, null, 2) + '\n');
      else if (diag.ok) io.stdout.write(ja ? `OK: ${label} エラーなし\n` : `OK: ${label} compiled with 0 errors.\n`);
      else io.stderr.write(formatDiagnosticsHuman(label, diag, lang));
      return diag.ok ? 0 : 1;
    }
    if (opts.fmt) {
      // an invalid source is an error message and exit code 1 (before: the exception of formatDpp was not caught: a stack trace)
      let out;
      try { out = dpp.formatDpp(src, { check: true }); } catch (e) {
        if (opts.json) io.stdout.write(JSON.stringify({ ok: false, error: String(e && e.message || e) }, null, 2) + '\n');
        else io.stderr.write(`Error: ${label}: ${displayMessage(e && e.message ? e.message : e,lang)}\n`);
        return 1;
      }
      io.stdout.write(out);
      return 0;
    }
    const fixed = dpp.fixDpp(src, { all: opts.all, file: label });
    if (opts.json) io.stdout.write(JSON.stringify(fixed, null, 2) + '\n');
    else io.stdout.write(fixed.source);
    return fixed.ok ? 0 : 1;
  }
  const isStdinMode = Boolean(opts.stdin);
  // a mistyped command name is one error, before the other arguments are read as files (before: "chek foo.dpp" printed a "file not
  // found" for chek with the suggestion and then another one for foo.dpp)
  if (!isStdinMode && opts.file && !opts.check && !opts.fix && !opts.fmt && !path.extname(opts.file) && !fs.existsSync(path.resolve(opts.file))) {
    const sug = dpp.didYouMean(opts.file, ALL_SUBCOMMANDS);
    if (sug) {
      io.stderr.write(ja ? `不明なコマンドです: ${opts.file}（"${sug}" のことですか？）\n` : `Error: unknown command "${opts.file}". Did you mean subcommand "${sug}"? (run "stateprove --help" for usage)\n`);
      return 2;
    }
  }
  if (!isStdinMode && opts.extraFiles && opts.extraFiles.length > 0) {
    const { createCliBatchTracker } = require('./cli-batch.cjs');
    const tracker = createCliBatchTracker({ strictCi: Boolean(opts.strictCi) });
    const allFiles = [opts.file, ...opts.extraFiles];
    const fileSet = new Set(allFiles);
    const mergeStructured = Boolean(opts.json || opts.sarif || opts.junit);
    const captured = [];
    for (const f of allFiles) {
      let replaced = false;
      const singleArgv = [];
      for (const tok of argv) {
        if (fileSet.has(tok)) {
          if (!replaced) { singleArgv.push(f); replaced = true; }
        } else {
          singleArgv.push(tok);
        }
      }
      if (mergeStructured) {
        let buf = '';
        const childIo = { ...io, stdout: { write: (s) => { buf += String(s); } } };
        tracker.recordExitCode(runCli(singleArgv, childIo));
        captured.push({ file: f, out: buf.trim() });
      } else {
        tracker.recordExitCode(runCli(singleArgv, io));
      }
    }
    if (mergeStructured) {
      if (opts.sarif) {
        let base = null;
        const results = [];
        for (const item of captured) {
          if (!item.out) continue;
          try {
            const doc = JSON.parse(item.out);
            if (!base && doc && doc.runs && doc.runs[0]) base = doc;
            if (doc && doc.runs && doc.runs[0] && Array.isArray(doc.runs[0].results)) {
              results.push(...doc.runs[0].results);
            }
          } catch {}
        }
        const merged = base
          ? { ...base, runs: [{ ...base.runs[0], results }] }
          : {
              $schema: 'https://json.schemastore.org/sarif-2.1.0.json',
              version: '2.1.0',
              runs: [{ tool: { driver: { name: 'Stateprove', version: require('../package.json').version, informationUri: 'https://github.com/hakura040/stateprove' } }, results }],
            };
        io.stdout.write(JSON.stringify(merged, null, 2) + '\n');
      } else if (opts.junit) {
        const suites = [];
        for (const item of captured) {
          if (!item.out) continue;
          const body = item.out
            .replace(/^<\?xml[^>]*\?>\s*/i, '')
            .replace(/^<testsuites[^>]*>\s*/i, '')
            .replace(/\s*<\/testsuites>\s*$/i, '')
            .trim();
          if (body) suites.push(body);
        }
        io.stdout.write('<?xml version="1.0" encoding="UTF-8"?>\n<testsuites>\n' + suites.join('\n') + '\n</testsuites>\n');
      } else {
        const items = captured.map((item) => {
          try { return JSON.parse(item.out); }
          catch { return { file: item.file, raw: item.out }; }
        });
        io.stdout.write(JSON.stringify(items, null, 2) + '\n');
      }
    }
    return tracker.finish();
  }
  const abs = isStdinMode ? null : path.resolve(opts.file);
  if (opts.explore || opts.verifyTyped) {
    try {
      const directory = opts.verifyTyped && abs && fs.statSync(abs).isDirectory();
      if (!abs || !directory && !['.cjs', '.ts', '.mts'].includes(path.extname(abs))) throw new Error('--explore needs a .cjs or .ts machine');
      if (opts.verifyTyped && (opts.explore || opts.actorSystem || (!directory && !/\.m?ts$/.test(abs)))) {
        throw new Error('verify expects a .ts machine without --explore or --actor-system');
      }
      const options = opts.verifyTyped ? {} : JSON.parse(fs.readFileSync(opts.explore, 'utf8'));
      if (opts.property) {
        const { evalExpr } = require('@stateprove/core/ir-stepper');
        const expression = xstate.parseExpr(opts.property);
        options.invariant = snapshot => evalExpr(expression, {
          vars: snapshot.context, inputs: {}, consts: {}, params: {},
        });
      }
      if (opts.verifyTyped) {
        options.strictCi=Boolean(opts.strictCi);
        options.propertySource=opts.property;
      }
      const explore = opts.actorSystem ? xstate.exploreActorSystem : xstate.exploreXState;
      options.timeoutMs = Math.min(options.timeoutMs ?? opts.timeoutMs, opts.timeoutMs);
      const result = opts.verifyTyped
        ? require('./verify-typed.cjs')[directory ? 'verifyDirectory' : 'verifyTyped'](abs, options)
        : explore(/\.m?ts$/.test(abs)
          ? require('./typed-machine.cjs').loadTypedMachine(abs, options.events) : require(abs), options);
      if (directory && result.attention.length) {
        io.stderr.write((ja?'未検証の候補':'Unchecked candidates')+' '+result.attention.map(a=>a.file).join(', ')+' (NO_DEFAULT_EXPORT)\n');
      }
      const report = { ...result, model: path.basename(abs), replay: result.trace,
        message: result.message || result.code, why: result.code,
        result: result.code === 'TARGET_UNREACHABLE' ? 'FAILS' : result.result };
      if (opts.traceBundle) {
        if (opts.actorSystem || opts.verifyTyped) throw new Error('Use --trace-bundle with --explore');
        const bundle = require('./trace-bundle.cjs').bundle(abs, options, opts.property, result);
        io.stdout.write(JSON.stringify(bundle, null, 2) + '\n');
      } else if (directory && (opts.junit || opts.sarif)) {
        writeProjectReports(opts.file,result,opts,io);
      } else if (opts.junit) io.stdout.write(toJunitXml(opts.file, report));
      else if (opts.sarif) {
        const sarif = toSarif(opts.file, report);
        for (const w of result.warnings || []) sarif.runs[0].results.push({
          ruleId: w.code, level: 'warning', message: { text: JSON.stringify(w) },
          locations: [{ physicalLocation: { artifactLocation: { uri: opts.file } } }],
        });
        io.stdout.write(JSON.stringify(sarif, null, 2) + '\n');
      } else io.stdout.write((opts.traceHtml ? require('./trace-html.cjs').renderTrace(result,lang)
        : JSON.stringify(result, null, 2)) + '\n');
      if (result.result === 'UNKNOWN') return 2;
      return result.result === 'FAILS' || result.code === 'TARGET_UNREACHABLE' ? 1 : 0;
    } catch (error) {
      if (opts.verifyTyped && /TS2613|TS1192|xstate-v6/.test(error.message)) {
        io.stderr.write(ja ? 'verify は v5 の default export 用です。v6 の静的解析には stateprove ts <model.ts> を使用してください。\n'
          : 'verify expects a v5 default export. For supported v6 models use stateprove ts <model.ts>.\n');
      }
      io.stderr.write((ja?'探索エラー: ':'Exploration error: ') + error.message + '\n');
      const issue={model:opts.file,result:'UNKNOWN',code:'PROJECT_ERROR',why:error.message};
      if (opts.junit) io.stdout.write(toJunitXml(opts.file,issue));
      else if (opts.sarif) io.stdout.write(JSON.stringify(toSarif(opts.file,issue),null,2)+'\n');
      return 2;
    }
  }
  const fileLabel = isStdinMode ? (opts.file || '<stdin>') : opts.file;
  const fileBase = isStdinMode ? (opts.file ? path.basename(opts.file) : '<stdin>.dpp') : path.basename(abs);
  if (!isStdinMode && !fs.existsSync(abs)) {
    const subSug = (!opts.check && !opts.fix && !opts.fmt) ? dpp.didYouMean(opts.file, KNOWN_SUBCOMMANDS) : null;
    io.stderr.write(ja ? `ファイルが見つかりません: ${opts.file}${subSug ? `（サブコマンド "${subSug}" のことですか？）` : ''}\n` : `Error: file not found: ${opts.file}${subSug ? ` (Did you mean subcommand "${subSug}"?)` : ''}\n`);
    return 2;
  }
  if (!isStdinMode && fs.statSync(abs).isDirectory()) {
    io.stderr.write(ja
      ? `エラー: "${opts.file}" はディレクトリです。モデルファイルを指定するか、TypeScript ディレクトリ検証には "stateprove verify ${opts.file}" を使用してください。\n`
      : `Error: "${opts.file}" is a directory. Pass a model file or use "stateprove verify ${opts.file}" for TypeScript directories.\n`);
    return 2;
  }

  const readInput = () => isStdinMode
    ? (io.stdinText !== undefined ? io.stdinText : fs.readFileSync(0, 'utf8'))
    : fs.readFileSync(abs, 'utf8');

  const ext = isStdinMode ? '.dpp' : path.extname(abs).toLowerCase();
  const isDpp = isStdinMode || ext === '.dpp';
  let M, res, dppSource = null;

  try {
    if (opts.check) {
      const src = fs.readFileSync(abs, 'utf8');
      const diag = dpp.diagnoseDpp(src, { file: path.basename(abs) });
      if (opts.json) {
        io.stdout.write(JSON.stringify(diag, null, 2) + '\n');
      } else if (diag.ok) {
        io.stdout.write(ja ? `OK: ${path.basename(abs)} エラーなし\n` : `OK: ${path.basename(abs)} compiled with 0 errors.\n`);
      } else {
        io.stderr.write(formatDiagnosticsHuman(opts.file, diag, lang));
      }
      return diag.ok ? 0 : 1;
    }
    if (opts.fix) {
      const src = fs.readFileSync(abs, 'utf8');
      const fixed = dpp.fixDpp(src, { all: opts.all, file: path.basename(abs) });
      if (opts.write && fixed.changed) fs.writeFileSync(abs, fixed.source, 'utf8');
      if (opts.json) {
        io.stdout.write(JSON.stringify(fixed, null, 2) + '\n');
      } else if (opts.write) {
        io.stdout.write(`${fixed.ok ? 'FIXED' : 'PARTIAL'}: applied ${fixed.applied.length} fix(es) to ${opts.file}${fixed.remaining.length ? `, ${fixed.remaining.length} diagnostic(s) remaining` : ''}.\n`);
        for (const a of fixed.applied) io.stdout.write(`  L${a.line}: ${displayMessage(a.why,lang)}\n`);
        if (fixed.needsDecision && !opts.all) {
          io.stdout.write(`  Hint: heuristic typo guesses are available. Re-run with --all to apply them.\n`);
        }
        if (fixed.remaining.length) io.stderr.write(formatDiagnosticsHuman(opts.file, { diagnostics: fixed.remaining }, lang));
      } else {
        io.stdout.write(fixed.source);
      }
      return fixed.ok ? 0 : 1;
    }
    if (opts.fmt) {
      const formatted = dpp.formatDpp(fs.readFileSync(abs, 'utf8'), { check: true });
      if (opts.write) fs.writeFileSync(abs, formatted, 'utf8');
      else io.stdout.write(formatted);
      return 0;
    }
    const onWarning = message => io.stderr.write('Conversion warning: ' + message + '\n');
    if (opts.fromMermaid) {
      const mmd = readInput();
      io.stdout.write(dpp.mermaidToDpp(mmd, { onWarning, modelName: path.basename(fileBase, ext) }));
      return 0;
    }
    if (opts.fromScxml) {
      const xml = readInput();
      io.stdout.write(dpp.scxmlToDpp(xml, { modelName: path.basename(fileBase, ext) }));
      return 0;
    }
    if (isDpp) {
      dppSource = readInput();
      if (opts.toMermaid) {
        io.stdout.write(dpp.dppToMermaid(dppSource, { onWarning, file: fileBase }));
        return 0;
      }
      if (opts.toXstate) {
        io.stdout.write(dpp.dppToXState(dppSource, { onWarning, file: fileBase }));
        return 0;
      }
      if (opts.toSvg) {
        io.stdout.write(dpp.dppToSvg(dppSource, { file: fileBase }));
        return 0;
      }
      if (opts.leanGen) {
        const g = dppLean.generateLean(dppSource, { name: path.basename(fileBase, '.dpp').replace(/[^A-Za-z0-9_]/g, '_') || 'Model' });
        if (!g.ok) {
          io.stderr.write(`Error: Lean 4 generation failed: ${(g.unsupported || [g.code || 'unknown']).join(', ')}\n`);
          return 2;
        }
        writeLeanOut(g.lean, opts, io);
        return 0;
      }
      if (opts.certifyLean) {
        const certRes = dppLean.certifyIc3(dppSource, {
          name: path.basename(fileBase, '.dpp').replace(/[^A-Za-z0-9_]/g, '_') || 'Model',
          lean: opts.leanBin,
          timeoutMs: opts.timeoutMs,
        });
        const accepted = certRes.ok === true && certRes.result === 'PROVED' && !!certRes.lean;
        if (opts.leanOut && accepted) {
          fs.writeFileSync(path.resolve(opts.leanOut), certRes.lean, 'utf8');
        }
        io.stdout.write(JSON.stringify({...certRes,lean:undefined}, null, 2) + '\n');
        return accepted ? 0 : 2;
      }
      if (opts.exportChc) {
        io.stdout.write(dpp.exportDppChc(dppSource, { file: fileBase }) + '\n');
        return 0;
      }
      if (opts.exportSmt2) {
        io.stdout.write(dpp.exportDppSmt2(dppSource, { file: fileBase, depth: opts.depth }) + '\n');
        return 0;
      }
      M = dpp.modelOf(dppSource, { file: fileBase });
      res = require('./proof-timeout.cjs')(M.name, opts.timeoutMs, () => {
        if (opts.property) return dpp.proveDppProperty(dppSource, { id: 'cli-prop', kind: 'invariant', expression: opts.property }, { timeoutMs: opts.timeoutMs, depth: opts.depth });
        return dpp.proveDpp(dppSource, {
          file: fileBase,
          timeoutMs: opts.timeoutMs,
          depth: opts.depth,
          solver: opts.solver,
          escalateZ3: opts.escalateZ3,
          skipOverflow: opts.skipOverflow,
          ablation: opts.ablation,
        });
      });
    } else {
      if (opts.leanGen || opts.certifyLean) {
        io.stderr.write('Error: --lean-gen and --certify-lean currently support .dpp models.\n');
        return 2;
      }
      const rawCfg = ext === '.json'
        ? JSON.parse(fs.readFileSync(abs, 'utf8').replace(/^\uFEFF/, ''))
        : require('./load-model.cjs').loadModel(abs);
      const unwrapXState = (mod) => {
        if (!mod || typeof mod !== 'object') return mod;
        if (mod.states || mod.config) return mod;
        if (mod.default && typeof mod.default === 'object' && (mod.default.states || mod.default.config)) return mod.default;
        const candidates = Object.values(mod).filter((v) => v && typeof v === 'object' && (v.states || v.config));
        return candidates.length === 1 ? candidates[0] : mod;
      };
      const cfg = unwrapXState(rawCfg);
      const xsOpts = { abstractEffects: opts.abstractEffects };
      if (opts.toDpp) {
        io.stdout.write(xstate.xstateToDpp(cfg, xsOpts));
        return 0;
      }
      if (opts.toMermaid) {
        io.stdout.write(dpp.dppToMermaid(xstate.xstateToIR(cfg, xsOpts), {onWarning}));
        return 0;
      }
      if (opts.toSvg) {
        io.stdout.write(dpp.dppToSvg(xstate.xstateToDpp(cfg, xsOpts)));
        return 0;
      }
      if (opts.exportChc) {
        M = xstate.xstateToIR(cfg, xsOpts);
        io.stdout.write(core.horn(core.encoder(M, { math: true })) + '\n');
        return 0;
      }
      if (opts.exportSmt2) {
        M = xstate.xstateToIR(cfg, xsOpts);
        io.stdout.write(core.unrollSmt2(core.encoder(M, { math: true }), opts.depth) + '\n');
        return 0;
      }
      if (opts.property) {
        const dppText = xstate.xstateToDpp(cfg, xsOpts);
        M = xstate.xstateToIR(cfg, xsOpts);
        res = dpp.proveDppProperty(dppText, { id: 'cli-prop', kind: 'invariant', expression: opts.property }, { timeoutMs: opts.timeoutMs, depth: opts.depth });
        if (!res.model && M && M.name) res.model = M.name;
      } else {
        // proveXState answers NOT_SUPPORTED itself (with --json, and the --abstract hint); the IR is made after it only when it was taken
        // (before: xstateToIR first threw Unsupported, a plain error that bypassed both)
        res = xstate.proveXState(cfg, {
          timeoutMs: opts.timeoutMs,
          depth: opts.depth,
          solver: opts.solver,
          escalateZ3: opts.escalateZ3,
          skipOverflow: opts.skipOverflow,
          ablation: opts.ablation,
          abstractEffects: opts.abstractEffects,
        });
        M = res.result === 'NOT_SUPPORTED' ? { name: res.model || 'Machine' } : xstate.xstateToIR(cfg, xsOpts);
      }
    }
  } catch (e) {
    if (isDpp && dppSource !== null) {
      const diag = dpp.diagnoseDpp(dppSource, { file: fileBase });
      if (!diag.ok && diag.diagnostics.length) {
        if (opts.json) io.stdout.write(JSON.stringify(diag, null, 2) + '\n');
        else io.stderr.write(formatDiagnosticsHuman(fileLabel, diag, lang));
        return 2;
      }
    }
    io.stderr.write(`${ja?'エラー':'Error'}: ${displayMessage(e && e.message ? e.message : e,lang)}\n`);
    return 2;
  }

  if (opts.json) {
    const {digest}=require('./scope.cjs');
    res={...res,scope:{kind:isDpp?'dpp':'xstate',source:digest(isDpp?dppSource:readInput()),
      ...(!isDpp && {ir:digest(JSON.stringify(M)),adapter:CLI_VERSION,abstract:!!opts.abstractEffects}),
      property:opts.property?digest(opts.property):null}};
  }
  if (opts.explain && isDpp && !opts.property) {
    res = {...res, explanation:require('./explain.cjs').explain(dppSource,res)};
  }
  const assessment = assessProof(res, { strictCi: opts.strictCi });
  if (opts.strictCi) {
    const { reasons } = assessment.ci;
    res = { ...res, ci: assessment.ci };
    if (reasons.length) io.stderr.write((ja ? '厳格なCI検査: ' : 'Strict CI: ') + reasons.join(', ') + '\n');
  }
  if (opts.emitLean) {
    if (!isDpp || !res.invariant || !['PROVED','PROVED_EXACT_REALS'].includes(res.result)) {
      io.stderr.write('A proved DPP model with an inductive invariant is required.\n');
      return 2;
    }
    try {
      const {lean} = dppLean.buildIc3Certificate(dppSource, res.invariant, {name:M.name.replace(/[^A-Za-z0-9_]/g,'_')});
      if (!lean) throw Error('Missing IC3 certificate');
      writeLeanOut(lean, opts, io);
    } catch (error) {
      io.stderr.write('Lean certificate unavailable: '+error.message+'\n');
      return 2;
    }
  } else if (!isDpp && (opts.emitNodeTest || opts.emitVitest)) {
    try {
      if (opts.property) throw Error('UNSUPPORTED_PROPERTY');
      io.stdout.write(xstate.generateActorRegression(M,res,{runner:opts.emitVitest?'vitest':'node'}));
    } catch (e) {
      io.stderr.write('XState v5 invariant or integer overflow counterexample required ('+e.message+').\n');
      return 2;
    }
  } else if (opts.emitNodeTest) {
    const code = isDpp && !opts.property && require('./node-regression.cjs').nodeRegression(res);
    if (!code) {
      io.stderr.write('A confirmed DPP model counterexample is required.\n');
      return 2;
    }
    io.stdout.write(code);
  } else if (opts.emitVitest) {
    if (res.result !== 'FAILS' || !Array.isArray(res.replay) || !res.replay.length) {
      io.stderr.write('A confirmed counterexample (FAILS) is required to emit a Vitest regression test.\n');
      return 2;
    }
    io.stdout.write(dpp.generateVitestFromReplay({
      modelName: res.model || M.name,
      replay: res.replay || [],
      code: res.code || res.result,
      kind: isDpp ? 'dpp' : 'xstate',
    }));
  } else if (opts.junit) {
    io.stdout.write(toJunitXml(fileLabel, res));
  } else if (opts.sarif) {
    io.stdout.write(JSON.stringify(toSarif(fileLabel, res), null, 2) + '\n');
  } else if (opts.jsonTrace) {
    const rec = {
      model: res.model,
      result: res.result,
      proofMs: res.proofMs,
      overflow: res.overflow ? res.overflow.result : null,
      ...(opts.verifyCert ? { certificateStatus: certificateStatus(res) } : {}),
      ...(res.ci ? {ci:res.ci} : {}),
      telemetry: res.telemetry || null,
      ablation: opts.ablation || null,
    };
    io.stdout.write(JSON.stringify(rec) + '\n');
  } else if (opts.json) {
    io.stdout.write(JSON.stringify(opts.verifyCert ? { ...res, certificateStatus: certificateStatus(res) } : res, null, 2) + '\n');
  } else {
    io.stdout.write(formatHuman(res, opts.verifyCert, isDpp, opts) + '\n');
  }

  return assessment.exitCode;
}

module.exports = { runCli, parseArgs, toSarif };
