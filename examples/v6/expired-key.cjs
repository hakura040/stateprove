'use strict';
// A payment service remembers idempotency keys only for a while. An order
// that is sent again after its key has expired can be charged twice.
//   node examples/v6/expired-key.cjs            compare all policies
//   node examples/v6/expired-key.cjs resend     one policy, exit code 1 on a violation
const {exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const POLICIES={
  resend:'send again with the same key',
  checkKeys:'ask first, the service looks at its unexpired keys',
  checkLedger:'ask first, the service looks at its ledger',
  unique:'send again, the service accepts each order number once, forever'
};
// charged counts the charges per order and is never deleted. keys expire.
// The key of an order is its order number, so every try uses the same key.
function payment(policy,{orders=1,expiry=true,tries=3,...extra}={}) {
  if (!Object.hasOwn(POLICIES,policy)) throw Error('Expected '+Object.keys(POLICIES).join(', '));
  const order=c=>c.order,again=policy.startsWith('check')?
    [{target:'checking',send:'CHECK',data:order}]:
    [{guard:c=>c.tries<tries,target:'waiting',send:'CHARGE',data:order,update:c=>({...c,tries:c.tries+1})},{target:'manual'}];
  const known=(c,id)=>Boolean(policy==='unique'?c.charged[id]:c.keys[id]);
  const paid=(c,id)=>Boolean(policy==='checkKeys'?c.keys[id]:c.charged[id]);
  return {
    count:orders,replyDelivery:'ordered',
    child:{
      initial:'ready',
      context:Array.from({length:orders},(_,i)=>({order:'A'+(i+1),tries:1})),
      states:{
        // LOST is a request that never reaches the service.
        ready:{on:{PAY:{target:'waiting',send:'CHARGE',data:order},LOST:{target:'waiting'}}},
        waiting:{on:{PAID:{target:'paid'},TIMEOUT:again}},
        checking:{on:{
          PAID:{target:'paid'},TIMEOUT:{target:'manual'},
          UNPAID:[{guard:c=>c.tries<tries,target:'waiting',send:'CHARGE',data:order,update:c=>({...c,tries:c.tries+1})},{target:'manual'}]
        }},
        paid:{},manual:{}
      }
    },
    // One timeout for every time an order can wait, so none runs out of them.
    events:['PAY','LOST',...Array(policy.startsWith('check')?2*tries:tries).fill('TIMEOUT')],
    awaiting:['waiting','checking'],
    parent:{
      context:{charged:{},keys:{}},
      replies:['PAID','UNPAID'],
      on:{
        CHARGE:{
          update:(c,{data:id})=>known(c,id)?c:
            {charged:{...c.charged,[id]:(c.charged[id]??0)+1},keys:{...c.keys,[id]:true}},
          reply:()=>'PAID'
        },
        CHECK:{reply:(c,{data:id})=>paid(c,id)?'PAID':'UNPAID'},
        EXPIRE:c=>({...c,keys:{}})
      }
    },
    parentEvents:expiry?['EXPIRE']:[],
    // Each order is charged at most once, and a paid order exactly once.
    // awaiting adds that no order waits forever: it ends paid or goes to a person.
    invariant:(counts,c,inFlight,children)=>children.every(({state,context:{order:id}})=>
      (c.charged[id]??0)<=1 && (state!=='paid' || c.charged[id]===1)),
    maxStates:50000,
    ...extra
  };
}
const step=({address,event:{type,to,message,repeat,copy}})=>type==='stateprove.deliver'?
  `${message} arrives${copy?' again':repeat?' (first of two)':''}`:type==='stateprove.lose'?`${message} is lost`:type;
const check=(policy,options)=>exploreReplicas(require('xstate-v6'),payment(policy,options));
// Conditions of the comparison, for one order.
const CASES={
  'no expiry':{expiry:false},
  'expiry':{},
  'expiry, 2 lost answers':{lostReplies:2},
  'expiry, 1 repeated answer':{duplicateReplies:1}
};
module.exports={POLICIES,CASES,payment,check,step};
if (require.main===module) {
  const chosen=process.argv[2];
  for (const policy of chosen?[chosen]:Object.keys(POLICIES)) {
    console.log(`${policy}: ${POLICIES[policy]??''}`);
    for (const [name,options] of Object.entries(CASES)) {
      const r=check(policy,options);
      console.log(`  ${name}: ${r.result}`+(r.trace?` ${r.code}: ${r.trace.map(step).join(' > ')}`:` (${r.states} states)`));
      if (chosen && r.result!=='EXHAUSTED') process.exitCode=1;
    }
  }
}
