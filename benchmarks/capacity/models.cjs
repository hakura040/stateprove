'use strict';
// Isomorphic rings. Each edge records the index of the next control state.
// The last edge writes -1 in the unsafe variant.
function ring(format,n,unsafe) {
  const edges=Array.from({length:n},(_,i)=>({
    from:'s'+i,to:'s'+((i+1)%n),value:unsafe && i===n-1?-1:(i+1)%n
  }));
  if (format==='dpp') return 'language dpp 1.0;\nmodel Ring {\n  var x: int = 0;\n  event NEXT;\n  initial s0;\n'+
    edges.map(({from})=>'  state '+from+' { invariant x >= 0; }').join('\n')+'\n'+
    edges.map(({from,to,value},i)=>'  transition T'+i+' from '+from+' on NEXT external to '+to+' priority normal { action { x = '+value+'; } }').join('\n')+'\n}\n';
  if (format==='v5') return JSON.stringify({id:'ring',initial:'s0',context:{x:0},meta:{invariant:'x >= 0'},
    states:Object.fromEntries(edges.map(({from,to,value})=>[from,{on:{NEXT:{target:to,actions:{type:'assign',assignment:{x:value}}}}}]))},null,2);
  return "import {createMachine} from 'xstate-v6';\nexport const machine=createMachine({id:'ring', initial:'s0', context:{x:0}, states:{\n"+
    edges.map(({from,to,value})=>from+":{on:{NEXT:({context})=>{return {target:'"+to+"',context:{x:"+value+"}};}}}").join(',\n')+
    '\n}});\nexport const invariant=({context})=>context.x>=0;\n';
}
// Each event independently toggles one bit. One control state, 2^bits snapshots.
function flags(format,bits) {
  const v5=format==='v5';
  return "const runtime=require('"+(v5?'xstate':'xstate-v6')+"');\n"+
    'const events=Array.from({length:'+bits+'},(_,i)=>({type:"FLIP"+i}));\n'+
    'const on=Object.fromEntries(events.map(({type},i)=>[type,'+
    (v5?'{actions:runtime.assign({x:({context})=>context.x^(1<<i)})}':'({context})=>({context:{x:context.x^(1<<i)}})')+
    ']));\nconst model=runtime.createMachine({id:"flags",initial:"open",context:{x:0},states:{open:{on}}});\n'+
    'module.exports={runtime,model,options:{events,maxStates:32768,invariant:s=>s.context.x>=0&&s.context.x<'+(2**bits)+'}};\n';
}
module.exports={ring,flags};
