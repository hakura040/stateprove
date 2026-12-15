'use strict';
const runtime = require('xstate-v6');
const model = runtime.createMachine({
  id:'payment',initial:'waiting',context:{charges:0},options:{maxIterations:100},
  states:{
    waiting:{on:{CONFIRM:{target:'paid',context:{charges:1}}}},
    paid:{on:{CONFIRM:{context:{charges:1}}}}
  }
});
module.exports={runtime,model,options:{
  events:[{type:'CONFIRM'}],
  invariant:s=>s.context.charges===(s.value==='paid'?1:0)
}};
