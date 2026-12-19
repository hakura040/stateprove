'use strict';
// A sufficient induction check over every action, independent of control
// flow. The generated engine remains the sole selector of transitions.
const MAX=9007199254740991n;
const min=(a,b)=>a<b?a:b;
const max=(a,b)=>a>b?a:b;
function need(ok) { if (!ok) throw Error('inconclusive interval'); }

function infer(m,deadline) {
  need(Date.now()<deadline && m.values.length<=32 && m.transitions.length<=64 &&
    m.states.length<=32 && !m.timers.length && m.events.every(e=>!e.parameters.length) &&
    m.states.every(s=>s.leaf && !s.parent && !s.entry && !s.exit));
  const constants=new Map(),initial=new Map();
  for (const v of m.values) {
    need(v.type==='int' && Number.isSafeInteger(v.initial.value) &&
      ['var','const'].includes(v.storage) && !constants.has(v.name) && !initial.has(v.name));
    (v.storage==='const'?constants:initial).set(v.name,BigInt(v.initial.value));
  }
  need(initial.size);
  function variable(e) {
    need(e.kind==='NameExpression' && e.parts.length===1 && initial.has(e.parts[0]));
    return e.parts[0];
  }
  function constant(e) {
    if (e.kind==='Literal' && e.literalType==='int') {
      const n=BigInt(e.value);
      need(n>=-MAX && n<=MAX);
      return n;
    }
    if (e.kind==='NameExpression' && e.parts.length===1) return constants.get(e.parts[0]);
  }
  // Accept only comparisons without arithmetic. Never assume an invariant
  // or a guard in order to justify the arithmetic of that condition itself.
  function restrict(e,env) {
    if (!e) return;
    need(e.kind==='BinaryExpression');
    if (e.operator==='AND') { restrict(e.left,env); restrict(e.right,env); return; }
    const op=e.operator;
    need(['==','!=','<','<=','>','>='].includes(op));
    const a=constant(e.left),b=constant(e.right);
    if (a===undefined) variable(e.left);
    if (b===undefined) variable(e.right);
    if ((a===undefined)===(b===undefined)) return;
    const id=variable(a===undefined?e.left:e.right);
    const c=a??b;
    const cmp=a===undefined?op:({'<':'>','>':'<','<=':'>=','>=':'<='}[op]??op);
    const [l,h]=env.get(id);
    env.set(id,[
      ['>','>=','=='].includes(cmp)?max(l,c+(cmp==='>'?1n:0n)):l,
      ['<','<=','=='].includes(cmp)?min(h,c-(cmp==='<'?1n:0n)):h
    ]);
  }
  const start=new Map([...initial].map(([x,n])=>[x,[n,n]]));
  for (const s of m.states) restrict(s.invariant,new Map(start));
  const blocks=m.transitions.map(t=>{
    need(Date.now()<deadline && t.triggerKind==='event' && t.sourceKind==='state' &&
      (!t.action || t.action.kind==='Block'));
    const guard=new Map([...initial.keys()].map(x=>[x,[-MAX,MAX]]));
    restrict(t.guard,guard);
    const writes=(t.action?.statements||[]).map(w=>{
      need(w.kind==='AssignmentStatement' && initial.has(w.target));
      const e=w.expression;
      const reset=constant(e);
      if (reset!==undefined) return {x:w.target,reset};
      need(e.kind==='BinaryExpression' && ['+','-'].includes(e.operator) &&
        variable(e.left)===w.target);
      const amount=constant(e.right);
      need(amount!==undefined);
      return {x:w.target,delta:e.operator==='+'?amount:-amount};
    });
    return {guard,writes};
  });
  // Propose independent extrema from final net increments or resets.
  // Intermediate values are deliberately checked in the second pass.
  const box=new Map(start);
  for (const {guard,writes} of blocks) {
    if ([...guard.values()].some(([l,h])=>l>h)) continue;
    const effect=new Map();
    for (const {x,reset,delta} of writes) {
      const prior=effect.get(x)??{fixed:false,n:0n};
      effect.set(x,reset!==undefined?{fixed:true,n:reset}:{fixed:prior.fixed,n:prior.n+delta});
    }
    for (const [x,{fixed,n}] of effect) {
      const [l,h]=box.get(x),[a,b]=guard.get(x);
      box.set(x,[fixed?min(l,n):n<0n?min(l,a+n):l,fixed?max(h,n):n>0n?max(h,b+n):h]);
    }
  }
  for (const [x,[l,h]] of box)
    need(-MAX<=l && l<=initial.get(x) && initial.get(x)<=h && h<=MAX);
  // Check closure without relying on the net effect used for discovery.
  for (const {guard,writes} of blocks) {
    need(Date.now()<deadline);
    const env=new Map();
    for (const [x,[l,h]] of box) {
      const [a,b]=guard.get(x);
      env.set(x,[max(l,a),min(h,b)]);
    }
    if ([...env.values()].some(([l,h])=>l>h)) continue;
    for (const {x,reset,delta} of writes) {
      const [l,h]=env.get(x);
      const [a,b]=reset!==undefined?[reset,reset]:[l+delta,h+delta];
      need(-MAX<=a && b<=MAX);
      env.set(x,[a,b]);
    }
    for (const [x,[a,b]] of env) {
      const [l,h]=box.get(x);
      need(l<=a && b<=h);
    }
  }
  return {kind:'INTEGER_BOX',bounds:[...box].map(([variable,[l,h]])=>
    ({variable,min:String(l),max:String(h)}))};
}
function integerBox(m,deadline) {
  try { return infer(m,deadline); } catch { return null; }
}
module.exports={integerBox};
