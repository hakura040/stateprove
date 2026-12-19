'use strict';
function counter(n=0) {
  const v5={id:'Counter',context:{n},meta:{invariant:'n >= 0'},initial:'A',
    states:{A:{on:{INC:{actions:{type:'assign',assignment:{n:'n + 1'}}}}}}};
  const v6=`import {createMachine} from 'xstate-v6';
export const machine=createMachine({id:'Counter',initial:'A',context:{n:${n}},states:{
  A:{on:{INC:({context})=>{return {context:{n:context.n+1}}}}}
}});
export const invariant=({context})=>context.n>=0;`;
  const dpp=`language dpp 1.0;
model Counter {
  var n: int = ${n};
  event INC;
  initial A;
  state A { invariant n >= 0; }
  transition Grow from A on INC internal priority normal { action { n = n + 1; } }
}`;
  return {v5,v6,dpp};
}
module.exports={counter};
