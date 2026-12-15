'use strict';
const runtime = require('xstate');
const model = runtime.createMachine({
  id:'payment', initial:'waiting', context:{charges:0},
  states:{
    waiting:{on:{CONFIRM:{target:'paid',actions:runtime.assign({charges:1})}}},
    paid:{on:{CONFIRM:{actions:runtime.assign({charges:1})}}}
  }
});
module.exports={runtime,model,options:{
  events:[{type:'CONFIRM'}],
  invariant:s=>s.context.charges<=1
}};
