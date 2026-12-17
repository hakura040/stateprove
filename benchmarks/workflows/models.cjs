'use strict';
const {createMachine,assign}=require('xstate');

// Each pair has the same safety condition and public events. Change only
// the implementation; the oracle below is independent of the IR evaluator.
const cases = {
  refund: {context:{paid:120,returned:0}, invariant:'returned <= paid',
    safe:c=>c.returned<=c.paid, start:'CAPTURE',event:'REFUND', nominal:80,
    guard:({context,event})=>event.n>0 && event.n<=context.paid,
    update:{returned:({context,event})=>event.n===context.paid?event.n+1:event.n},
    fix:{returned:({event})=>event.n}},
  balance: {context:{balance:87},invariant:'balance >= 0',
    safe:c=>c.balance>=0,start:'OPEN',event:'DEBIT',nominal:10,
    guard:({context,event})=>event.n>0 && event.n<=context.balance,
    update:{balance:({context,event})=>context.balance-event.n-1},
    fixedGuard:({context,event})=>event.n>0 && event.n<context.balance},
  inventory: {context:{stock:75,held:13},invariant:'held <= stock',
    safe:c=>c.held<=c.stock,start:'QUOTE',event:'HOLD',nominal:15,
    guard:({context,event})=>event.n>0 && event.n<=context.stock,
    update:{held:({context,event})=>context.held+event.n},
    fixedGuard:({context,event})=>event.n>0 && event.n<=context.stock-context.held},
  retry: {context:{attempts:0},invariant:'attempts <= 3',safe:c=>c.attempts<=3,
    start:'BEGIN',event:'RETRY',repeat:true,
    guard:({context})=>context.attempts<=3, fixedGuard:({context})=>context.attempts<3,
    update:{attempts:({context})=>context.attempts+1}},
  auth: {context:{valid:1,granted:0},invariant:'granted <= valid',safe:c=>c.granted<=c.valid,
    start:'REVOKE',setup:{valid:0},event:'ACCESS',update:{granted:1},fixedGuard:({context})=>context.valid===1},
  lock: {context:{ownerA:0,ownerB:0},invariant:'ownerA + ownerB <= 1',safe:c=>c.ownerA+c.ownerB<=1,
    start:'LOCK_A',setup:{ownerA:1},event:'LOCK_B',update:{ownerB:1},fixedGuard:({context})=>context.ownerA===0},
  queue: {context:{applied:0},invariant:'applied <= 1',safe:c=>c.applied<=1,
    start:'DELIVER',setup:{applied:1},event:'REDELIVER',update:{applied:({context})=>context.applied+1},
    fixedGuard:({context})=>context.applied===0},
  approval: {context:{approved:0,sent:0},invariant:'sent <= approved',safe:c=>c.sent<=c.approved,
    start:'DRAFT',event:'SEND',update:{sent:1},fixedGuard:({context})=>context.approved===1},
  conveyor: {context:{running:1,service:0},invariant:'running + service <= 1',safe:c=>c.running+c.service<=1,
    start:'REQUEST_SERVICE',event:'SERVICE',update:{service:1},fix:{running:0,service:1}}
};

function make(name,fixed=false) {
  const c=cases[name];
  const machine=createMachine({id:name,context:{...c.context},initial:'idle',meta:{invariant:c.invariant},states:{
    idle:{on:{[c.start]:{target:'active',...(c.setup?{actions:assign(c.setup)}:{})}}},
    active:{on:{[c.event]:{target:c.repeat?'active':'done',guard:fixed&&c.fixedGuard||c.guard,
      actions:assign(fixed&&c.fix||c.update)}}},done:{}
  }});
  const options=c.nominal?{eventParameters:{[c.event]:['n']}}:{};
  return {machine,options};
}
module.exports={cases,make};
