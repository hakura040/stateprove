'use strict';
const fs=require('node:fs');
const {digest}=require('./scope.cjs');

function runTypeScript(args,io,ja,{actor=false,check=false}={}) {
  const files=args.filter(a=>a!=='--json');
  if (args.length>2 || files.length!==1 || !/\.ts(?:\.txt)?$/.test(files[0])) {
    io.stderr.write((ja?'使い方':'Usage')+' stateprove ts <model.ts|model.ts.txt> [--json]\n');
    return 2;
  }
  let report;
  try {
    report=analyzeSource(fs.readFileSync(files[0],'utf8'),{replayFile:actor?files[0]:undefined});
  } catch (err) {
    report={result:'UNKNOWN',code:err.code||'TS_ERROR',reason:err.message};
  }
  if (check) report.analysis='symbolic';
  io.stdout.write(JSON.stringify(report,null,2)+'\n');
  return report.result==='PROVED'?0:report.result==='FAILS'?1:2;
}
function analyzeSource(source,{timeoutMs=5000,replayFile,eventParameters}={}) {
  let report;
  try {
    const api=require('@stateprove/xstate/typescript.cjs');
    report=api.prove(source,{timeoutMs,eventParameters});
    if (replayFile && report.result==='FAILS') {
      if (report.confirmation?.reason==='REPLAY_LIMIT')
        return {...report,result:'UNKNOWN',code:'REPLAY_LIMIT',modelResult:'FAILS'};
      const runtime=require('node:module').createRequire(require('node:path').resolve(replayFile))('xstate-v6');
      report.confirmation=api.replayTrusted(source,runtime,report,{eventParameters});
      if (!report.confirmation.confirmed) {
        report.result='UNKNOWN';
        report.code='REPLAY_MISMATCH';
      }
    }
    if (report.result!=='UNKNOWN') {
      const {config,invariant}=api.parse(source);
      const ts=require('typescript');
      const printer=ts.createPrinter({removeComments:true,newLine:ts.NewLineKind.LineFeed});
      const fingerprint=node=>digest(printer.printNode(ts.EmitHint.Unspecified,node,node.getSourceFile()));
      report.scope={kind:'ts',...(eventParameters?{eventParameters:digest(JSON.stringify(eventParameters))}:{}),machine:digest(JSON.stringify(Object.entries(config).map(([key,node])=>[key,fingerprint(node)]))),
        invariant:fingerprint(invariant)};
      if (ts.isArrowFunction(invariant) && invariant.body.kind===ts.SyntaxKind.TrueKeyword) {
        report.warnings=[...(report.warnings||[]),{code:'TRIVIAL_INVARIANT'}];
      }
    }
  } catch (err) {
    report={result:'UNKNOWN',code:err.code||'TS_ERROR',reason:err.message};
  }
  return report;
}
module.exports={runTypeScript,analyzeSource};
