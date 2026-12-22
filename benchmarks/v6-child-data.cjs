'use strict';
// N buyers pay once and may retry after a timeout. The parent charges
// each order once. Fresh process per cell:
// node benchmarks/v6-child-data.cjs <n> <tries> <distinct|same|none> [full]
// none keeps the attempt in the state name and sends no data.
const x=require('xstate-v6'),{exploreReplicas}=require('@stateprove/xstate/v6.cjs');
const [size,limit,data,search]=process.argv.slice(2),n=Number(size),tries=Number(limit);
if (!Number.isInteger(n) || n<1 || n>5 || !Number.isInteger(tries) || tries<1 || tries>4 || !['distinct','same','none'].includes(data) ||
  (search!==undefined && (search!=='full' || n>2))) throw Error('Expected 1..5, 1..4, a data mode and optionally full (up to 2)');
const own=data!=='none',order=c=>({order:c.order,amount:c.amount}),states={paid:{},gaveUp:{}};
if (own) {
  states.idle={on:{PAY:{target:'waiting',send:'CHARGE',data:order}}};
  states.waiting={on:{PAID:{target:'paid'},TIMEOUT:[{guard:c=>c.attempts<tries,target:'waiting',send:'CHARGE',data:order,
    update:c=>({...c,attempts:c.attempts+1})},{target:'gaveUp'}]}};
} else {
  states.idle={on:{PAY:{target:'waiting1',send:'CHARGE'}}};
  for (let i=1;i<=tries;i++) states['waiting'+i]={on:{PAID:{target:'paid'},
    TIMEOUT:i<tries?{target:'waiting'+(i+1),send:'CHARGE'}:{target:'gaveUp'}}};
}
const start=performance.now();
const r=exploreReplicas(x,{count:n,replyDelivery:'ordered',symmetry:!search,maxStates:200000,maxFrontier:200000,
  events:['PAY',...Array(tries).fill('TIMEOUT')],
  child:{initial:'idle',states,...(own?{context:Array.from({length:n},(_,i)=>({order:data==='same'?'O':'O'+i,amount:10,attempts:1}))}:{})},
  parent:{context:{charged:{}},replies:['PAID'],on:{CHARGE:{reply:()=>'PAID',
    ...(own?{update:(c,{data:d})=>c.charged[d.order]?c:{charged:{...c.charged,[d.order]:d.amount}}}:{})}}},
  invariant:(counts,c,f,children)=>!own || children.every(({context:o})=>(c.charged[o.order]??0)<=o.amount)});
const ms=performance.now()-start;
if (r.result!=='EXHAUSTED') throw Error(JSON.stringify(r));
console.log(JSON.stringify({n,tries,data,search:search?'full':'reduced',states:r.states,edges:r.transitions,
  ms:+ms.toFixed(2),peakRssMiB:+(process.resourceUsage().maxRSS/1024).toFixed(1)}));
