'use strict';
const runtime = require('xstate-v6');
const model = runtime.createMachine({
  id:'retry', initial:'active', context:{count:0}, options:{maxIterations:100},
  states:{active:{on:{
    RETRY:({context})=>({context:{count:context.count+1}}),
    RESET:()=>({context:{count:0}})
  }}}
});
const invariant=s=>s.context.count<=11;
module.exports={runtime,model,options:{events:[{type:'RETRY'},{type:'RESET'}],invariant},actorInvariant:invariant};
