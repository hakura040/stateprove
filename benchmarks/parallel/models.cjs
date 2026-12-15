'use strict';
// Original finite models. Only labels in a participant's alphabet require
// synchronization. Declaring a transition therefore changes its alphabet.
function machine(id,states,rows) {
  return {id,states,initial:states[0],events:[...new Set(rows.map(r=>r[1]))],
    transitions:rows.map(([from,event,to])=>({from,event,to}))};
}
function exclusion(n,broken) {
  const users=Array.from({length:n},(_,i)=>'u'+i);
  const lock=machine('lock',['free',...users],users.flatMap(id=>[
    ['free','take'+id,id],[id,'release'+id,'free']
  ]));
  const workers=users.map(id=>machine(id,['idle','inside'],[
    ['idle','take'+id,'inside'],['inside','release'+id,'idle'],
    ...(broken && id==='u0'?[['idle','bypass','inside']]:[])
  ]));
  const forbidden=users.flatMap((id,i)=>users.slice(i+1).map(other=>({[id]:'inside',[other]:'inside'})));
  return {machines:[lock,...workers],forbidden};
}
function commit(n,broken) {
  const machines=Array.from({length:n},(_,i)=>machine('db'+i,['open','ready','committed','aborted'],[
    ['open','prepare'+i,'ready'],['open','cancel','aborted'],['ready','cancel','aborted'],
    ['ready',broken && !i?'early':'commit','committed']
  ]));
  return {machines,forbidden:[{db0:'committed',db1:'open'},{db0:'committed',db1:'ready'}]};
}
function crossing(_,broken) {
  const gate=machine('gate',['open','closed','occupied'],[
    ['open','close','closed'],['closed','enter','occupied'],['occupied','leave','closed'],
    ['closed','raise','open'],...(broken?[['occupied','raise','open']]:[])
  ]);
  const train=machine('train',['away','approaching','crossing'],[
    ['away','approach','approaching'],['approaching','enter','crossing'],['crossing','leave','away']
  ]);
  return {machines:[train,gate],forbidden:[{train:'crossing',gate:'open'}]};
}
function dining(n,broken) {
  const machines=[],forbidden=[];
  for (let i=0;i<n;i++) {
    const prev=(i+n-1)%n;
    machines.push(machine('p'+i,['thinking','hungry','eating'],[
      ['thinking','left'+i,'hungry'],['hungry','right'+i,'eating'],['eating','put'+i,'thinking']
    ]));
    machines.push(machine('f'+i,['free','left','right'],[
      ['free','left'+i,'left'],['free','right'+prev,'right'],
      ['left','put'+i,'free'],['right','put'+prev,'free'],
      ...(broken && !i?[['left','right'+prev,'right']]:[])
    ]));
    forbidden.push({['p'+i]:'eating',['p'+prev]:'eating'});
  }
  return {machines,forbidden};
}
function corpus() {
  return [[crossing,[1]],[exclusion,[2,6]],[commit,[2,6,10]],[dining,[3,5]]].flatMap(([make,sizes])=>
    sizes.flatMap(n=>[false,true].map(broken=>({
      name:make.name+'-'+n+(broken?'-bug':'-safe'),expected:broken?'FAILS':'PROVED',
      ...make(n,broken)
    }))));
}
module.exports={corpus};
