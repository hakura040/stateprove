'use strict';
const path = require('node:path');

function runXState(args, io, tools) {
  const {ja} = tools;
  const help = args.includes('--help') || args.includes('-h');
  const flags = args.filter(a => a.startsWith('-'));
  const files = args.filter(a => !a.startsWith('-'));
  const prove = flags.includes('--prove');
  const actor = flags.includes('--actor');
  const [file] = files;
  const json = prove && file?.endsWith('.json');
  if (help || (json && actor) || files.length !== 1 || new Set(flags).size !== flags.length ||
      flags.some(f => !['--actor','--prove','--json'].includes(f)) ||
      !json && !(prove ? /\.ts(?:\.txt)?$/ : /\.cjs$/).test(file)) {
    (help ? io.stdout : io.stderr).write(
      'stateprove xstate <trusted.cjs> [--actor] [--json]\n' +
      'stateprove xstate <model.json> --prove [--json]\n' +
      'stateprove xstate <model.ts|model.ts.txt> --prove [--actor] [--json]\n' +
      (ja ? 'CJS は実行されます。--actor は信頼できるモデルでのみ使用してください。\n'
          : 'CJS executes project code. Use --actor only with trusted models.\n'));
    return help ? 0 : 2;
  }
  if (json) {
    try {
      const model = JSON.parse(require('node:fs').readFileSync(file,'utf8'));
      if (typeof model?.meta?.invariant !== 'string' || !model.meta.invariant.trim())
        throw Error('EXPECTED_META_INVARIANT');
      const report = require('@stateprove/xstate').proveXState(model);
      if (report.result === 'PROVED' && report.overflow?.result !== 'NONE') {
        report.result = 'UNKNOWN';
        report.code = 'UNPROVEN_INTEGER_SAFETY';
      }
      io.stdout.write(JSON.stringify({...report,analysis:'symbolic'},null,2)+'\n');
      return report.result === 'PROVED' ? 0 : report.result === 'FAILS' ? 1 : 2;
    } catch (err) {
      io.stdout.write(JSON.stringify({result:'UNKNOWN',analysis:'symbolic',code:'MODEL_ERROR',reason:String(err.message || err)})+'\n');
      return 2;
    }
  }
  if (prove) return require('./typescript.cjs').runTypeScript([file],io,ja,{actor,check:true});
  let report;
  try {
    const config = require(path.resolve(file));
    const {runtime,model,options} = config;
    if (typeof options?.invariant !== 'function') throw Error('EXPECTED_INVARIANT');
    if (typeof runtime?.systemTransition === 'function')
      return require('./v6.cjs').runV6([file],io,{...tools,config,actor,check:true});
    if (typeof runtime?.initialTransition !== 'function' || typeof model?.getInitialSnapshot !== 'function')
      throw Error('UNSUPPORTED_RUNTIME');
    const allowed = ['events','invariant','input','maxStates','timeoutMs','timeStepMs'];
    if (Object.keys(config).some(k => !['runtime','model','options'].includes(k)) ||
        Object.keys(options).some(k => !allowed.includes(k))) throw Error('UNSUPPORTED_V5_OPTIONS');
    report = require('@stateprove/xstate').exploreXState(model,{...options,xstate:runtime,replayOnActor:actor});
    report.analysis = 'finite';
    if (report.result === 'FAILS' && actor) {
      if (!report.replays?.trace?.matched) throw Error('REPLAY_MISMATCH');
      report.confirmation = {confirmed:true,mode:'ACTOR',step:report.trace.length-1};
    }
    if (report.result === 'EXHAUSTED' && !report.transitions)
      report = {...report,result:'UNKNOWN',code:'NO_TRANSITIONS'};
    io.stdout.write(JSON.stringify(report,null,2)+'\n');
  } catch (err) {
    io.stdout.write(JSON.stringify({result:'UNKNOWN',code:'PROJECT_ERROR',reason:String(err.message || err)})+'\n');
    return 2;
  }
  return report.result === 'EXHAUSTED' ? 0 : report.result === 'FAILS' ? 1 : 2;
}
module.exports = {runXState};
