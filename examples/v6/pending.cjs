'use strict';
const runtime = require('xstate-v6');
const pay = runtime.createAsyncLogic({id:'pay',run:async()=>{throw Error('Must never execute');}});
const root = runtime.createMachine({id:'order',initial:'waiting',options:{maxIterations:100},states:{
  waiting:{invoke:{id:'pay',src:pay,onDone:{target:'paid'},onError:{target:'error'}}},
  paid:{},error:{}
}});
module.exports={runtime,model:{root},system:true,options:{
  events:[],untilMs:30,tickMs:10,
  responses:()=>[{kind:'resolve',data:true},{kind:'reject',data:'failed'}],
  invariant:s=>s.now<30 || s.actors.order.snapshot.value!=='waiting'
}};
