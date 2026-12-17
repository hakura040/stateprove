'use strict';
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');

// Event Ej advances j+1 places. Only the last state's last event can fail.
function branch(format, n, width, bug) {
  const events = Array.from({length: width}, (_, j) => 'E'+j);
  const states = {};
  const lines = ['language dpp 1.0;', 'model Branch {', 'var x: int = 0;',
    ...events.map(e => 'event '+e+';'), 'initial s0;'];
  for (let i = 0; i < n; i++) lines.push('state s'+i+' { invariant x >= 0; }');
  for (let i = 0; i < n; i++) {
    const on = {};
    states['s'+i] = { on };
    events.forEach((event, j) => {
      const to = (i+j+1)%n;
      const x = bug && i === n-1 && j === width-1 ? -1 : to;
      on[event] = { target: 's'+to, actions: { type: 'assign', assignment: { x } } };
      lines.push(`transition T${i}_${j} from s${i} on ${event} external to s${to} priority normal { action { x = ${x}; } }`);
    });
  }
  return format === 'v5' ? { id:'branch', initial:'s0', context:{x:0}, meta:{invariant:'x >= 0'}, states }
    : lines.concat('}').join('\n');
}

function measure(format, n, width, bug, mode) {
  const prove = format === 'v5' ? require('../../packages/xstate').proveXState : require('../../packages/dpp').proveDpp;
  const model = branch(format, n, width, bug);
  const opts = { timeoutMs: 5000 };
  if (mode !== 'auto') opts.quickConcrete = mode === 'on';
  const start = performance.now();
  const r = prove(model, opts);
  const ms = Math.round(performance.now()-start);
  assert.equal(r.result, bug ? 'FAILS' : 'PROVED');
  if (bug) {
    assert.equal(r.code, format === 'v5' ? 'INVARIANT_VIOLATION' : 'INVARIANT_FALSE');
    if (r.method === 'concrete') assert.equal(r.replay.length, Math.ceil((n-1)/width)+2);
  }
  console.log(JSON.stringify({format,n,width,bug,mode,ms,result:r.result,steps:r.replay?.length,method:r.method}));
}

if (require.main === module) {
  const [, , format, n, width, bug, mode] = process.argv;
  if (format) measure(format,+n,+width,+bug,mode);
  else for (let i=0; i<3; i++) for (const f of ['v5','dpp']) {
    for (const [size,w] of [[16,4],[32,2],[32,8]]) for (const b of [1,0]) {
      for (const m of i%2 ? ['on','off'] : ['off','on']) {
        const run = spawnSync(process.execPath,[__filename,f,size,w,b,m],{stdio:'inherit',timeout:30000});
        assert.equal(run.status,0);
      }
    }
  }
}
module.exports = { branch };
