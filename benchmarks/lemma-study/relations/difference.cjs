'use strict';
const d = require('@stateprove/dpp');
function pipeline(n, bug=false) {
  const lines = ['language dpp 1.0;', 'model Paired {','var x: int = 0; var y: int = 0;', 'event GO; event BOTH; initial S0;'];
  for(let i=0;i<=n;i++) {
    lines.push('state S'+i+' { invariant x >= y AND x - y <= '+n+'; }');
    lines.push('transition Both'+i+' from S'+i+' on BOTH internal priority normal { action { x = x + 1; y = y + 1; } }');
    const update = i===n ? 'y = y + '+n : 'x = x + '+(bug && i===0 ? 2 : 1);
    lines.push('transition Go'+i+' from S'+i+' on GO external to S'+((i+1)%(n+1))+' priority normal { action { '+update+'; } }');
  }
  return lines.join('\n')+'\n}';
}
if(require.main===module) for(const n of [3,6,10]) {
  const r=d.proveDpp(pipeline(n),{timeoutMs:6000,skipOverflow:true});
  console.log(JSON.stringify({n,result:r.result,ms:r.ms,queries:r.telemetry?.queries,lemmas:r.modelLemmas?.map(l=>l.kind)}));
}
module.exports = pipeline;
