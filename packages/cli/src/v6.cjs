'use strict';
const path=require('node:path');
const {digest}=require('./scope.cjs');

function runV6(args,io,{toSarif,toJunitXml,ja,config,actor=false,check=false,explicitReplay=false}) {
  if (args.includes('--actor')) {
    actor=true;
    args=args.filter(a=>a!=='--actor');
  }
  const initialOnly=args.includes('--initial-only');
  if (initialOnly) args=args.filter(a=>a!=='--initial-only');
  const formats=args.filter(a=>a.startsWith('--'));
  const [file]=args.filter(a=>!a.startsWith('--'));
  const [format='--json']=formats;
  if (!file?.endsWith('.cjs') || args.length!==formats.length+1 || formats.length>1 || !['--json','--sarif','--junit'].includes(format)) {
    io.stderr.write((ja?'使い方':'Usage')+' stateprove v6 <trusted.cjs> [--actor] [--json|--junit|--sarif] [--initial-only]\n');
    return 2;
  }
  let report;
  try {
    const v6=require('@stateprove/xstate/v6.cjs');
    const {runtime,model,system=false,options,actorInvariant}=config || require(path.resolve(file));
    if (typeof system!=='boolean') throw Error('INVALID_MODE');
    const run=system?v6.exploreSystem:v6.explore;
    report=run(runtime,model,options);
    // Fingerprint trusted runtime options without exposing the input in reports.
    const assumptions=JSON.stringify({input:options.input,fairness:options.fairness,
      responses:options.responses,actorInvariant,deliveries:options.deliveries,
      requireDelivery:options.requireDelivery},(_,v)=>typeof v==='function'?String(v):v);
    report.scope={kind:'v6',initialOnly,system,invariant:digest(String(options.invariant)),
      assumptions:digest(assumptions),events:options.events,untilMs:options.untilMs,tickMs:options.tickMs,
      maxDepth:options.maxDepth??100,maxStates:options.maxStates??1000};
    if (report.result==='EXHAUSTED' && report.transitions===0 && !initialOnly) {
      report.result='UNKNOWN';
      report.code='NO_TRANSITIONS';
      report.reason=ja?'遷移がありません。イベントとタイマーを確認し、初期状態のみなら --initial-only を指定してください。':'No transitions. Check events and timers or explicitly request --initial-only.';
    }
    if (report.result==='EXHAUSTED' && initialOnly && report.transitions!==0) {
      report.result='UNKNOWN';
      report.code='EXPECTED_INITIAL_ONLY';
    }
    if (report.result==='FAILS') {
      const predicate=explicitReplay && !actor ? undefined : actorInvariant ?? (actor && !system ? options.invariant : undefined);
      report.confirmation=actor && typeof predicate!=='function'
        ? {confirmed:false,reason:'ACTOR_INVARIANT_REQUIRED'}
        : v6.replay(runtime,model,options,JSON.parse(JSON.stringify(report.trace)),{system,actorInvariant:predicate});
      const sameFailure=report.confirmation.code===(report.code==='UNDELIVERABLE'?report.code:undefined) &&
        JSON.stringify(report.confirmation.blocked)===JSON.stringify(report.blocked);
      if (!sameFailure || !report.confirmation.confirmed || (actor && report.confirmation.mode!=='ACTOR')) {
        report.result='UNKNOWN';
        report.code='REPLAY_MISMATCH';
      }
    }
  } catch (err) {
    if (err.code==='MODULE_NOT_FOUND' && err.message.startsWith("Cannot find module 'xstate-v6'")) {
      io.stderr.write((ja?'プロジェクトで実行してください':'Run in the project')+' npm install -D -E xstate-v6@npm:xstate@6.0.0-beta.12\n');
    }
    report={result:'UNKNOWN',code:'PROJECT_ERROR',reason:String(err?.message||err)};
  }
  if (check) report.analysis='finite';
  const ci={...report,model:path.basename(file),replay:report.trace,why:report.reason||report.code};
  const output=format==='--junit'?toJunitXml(file,ci)
    :JSON.stringify(format==='--sarif'?toSarif(file,ci):report,null,2)+'\n';
  io.stdout.write(output);
  return report.result==='EXHAUSTED'?0:report.result==='FAILS'?1:2;
}
module.exports={runV6};
