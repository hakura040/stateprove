'use strict';
// Static inductive lemma for translations with one common direction.
// Every reachable vector has v = initial + stride * k for one integer k.
// Check ALL action blocks, irrespective of control state or priority.
// No simulation or transition selection is performed here.
const MAX=9007199254740991n;
const abs=x=>x<0n?-x:x;
function need(x) { if (!x) throw Error('unsupported integer lemma'); }
function gcd(a,b) {
  a=abs(a); b=abs(b);
  while (b) [a,b]=[b,a%b];
  return a;
}
function floor(a,b) { return a/b-(a%b<0n?1n:0n); } // b > 0
function infer(m,deadline) {
  need(m.values.length<=32 && m.transitions.length<=64 && m.states.length<=32 &&
    !m.timers.length && m.events.every(e=>!e.parameters.length) &&
    m.states.every(s=>s.leaf && !s.parent && !s.entry && !s.exit));
  const base=new Map(),vars=new Set();
  for (const v of m.values) {
    need(v.type==='int' && ['var','const'].includes(v.storage) &&
      Number.isSafeInteger(v.initial.value) && !base.has(v.name));
    base.set(v.name,BigInt(v.initial.value));
    if (v.storage==='var') vars.add(v.name);
  }
  function name(e) {
    need(e.kind==='NameExpression' && e.parts.length===1 && base.has(e.parts[0]));
    return e.parts[0];
  }
  function literal(e) {
    if (e.kind==='Literal') {
      need(e.literalType==='int');
      const n=BigInt(e.value);
      need(abs(n)<=MAX);
      return n;
    }
    const id=name(e);
    need(!vars.has(id));
    return base.get(id);
  }
  const blocks=m.transitions.map(t=>{
    need(Date.now()<deadline && t.triggerKind==='event' && t.sourceKind==='state' &&
      (!t.action || t.action.kind==='Block'));
    const delta=new Map(),writes=[];
    for (const w of t.action?.statements||[]) {
      const id=w.target,e=w.expression;
      need(w.kind==='AssignmentStatement' && vars.has(id) && e.kind==='BinaryExpression' &&
        (e.operator==='+' || e.operator==='-') && name(e.left)===id);
      const d=(delta.get(id)||0n)+(e.operator==='+'?1n:-1n)*literal(e.right);
      delta.set(id,d);
      writes.push([id,d]);
    }
    return {guard:t.guard,delta,writes};
  });
  const pivot=[...vars].find(x=>blocks.some(b=>b.delta.get(x)));
  need(pivot);
  const unit=blocks.reduce((g,b)=>gcd(g,b.delta.get(pivot)||0n),0n);
  const sample=blocks.find(b=>b.delta.get(pivot));
  const scale=sample.delta.get(pivot)/unit;
  const stride=new Map();
  for (const x of base.keys()) {
    const d=sample.delta.get(x)||0n;
    need(d%scale===0n);
    stride.set(x,d/scale);
  }
  // Intersection with a*k <= b, including negative coefficients.
  function constrain(r,a,b) {
    if (a>0n) { const h=floor(b,a); if(h<r.hi) r.hi=h; }
    else if (a<0n) { const l=-floor(b,-a); if(l>r.lo) r.lo=l; }
    else if (b<0n) r.hi=r.lo-1n;
  }
  function operand(e) {
    if (e.kind==='Literal') return [literal(e),0n];
    const x=name(e);
    return [base.get(x),stride.get(x)];
  }
  function restrict(e,r) {
    if (!e) return;
    need(e.kind==='BinaryExpression');
    const op=e.operator;
    if (op==='AND') { restrict(e.left,r); restrict(e.right,r); return; }
    const [x,a]=operand(e.left),[y,b]=operand(e.right);
    need(['<','<=','>','>=','==','!='].includes(op));
    if (['<','<=','=='].includes(op)) constrain(r,a-b,y-x-(op==='<'?1n:0n));
    if (['>','>=','=='].includes(op)) constrain(r,b-a,x-y-(op==='>'?1n:0n));
    // Ignoring != only enlarges the set of possible writes.
  }
  const safe={lo:-2n*MAX,hi:2n*MAX};
  for (const [x,v] of base) {
    constrain(safe,stride.get(x),MAX-v);
    constrain(safe,-stride.get(x),MAX+v);
  }
  // Invariants are checked for arithmetic syntax, never assumed.
  for (const s of m.states) restrict(s.invariant,{...safe});
  let lo=0n,hi=0n;
  for (const block of blocks) {
    need(Date.now()<deadline);
    const step=(block.delta.get(pivot)||0n)/unit;
    for (const [x,d] of stride) need((block.delta.get(x)||0n)===step*d);
    const r={...safe};
    restrict(block.guard,r);
    if (r.lo>r.hi) continue;
    if (step>0n && hi<r.hi+step) hi=r.hi+step;
    if (step<0n && lo>r.lo+step) lo=r.lo+step;
  }
  need(lo>=safe.lo && hi<=safe.hi);
  for (const block of blocks) {
    const r={lo,hi};
    restrict(block.guard,r);
    if (r.lo>r.hi) continue;
    for (const [x,d] of block.writes) for (const k of [r.lo,r.hi])
      need(abs(base.get(x)+stride.get(x)*k+d)<=MAX);
  }
  const bounds=[...vars].map(variable=>{
    const start=base.get(variable),d=stride.get(variable);
    return {variable,start:String(start),stride:String(d),
      min:String(start+d*(d<0n?hi:lo)),max:String(start+d*(d<0n?lo:hi))};
  });
  return {kind:'INTEGER_LATTICE',lo:String(lo),hi:String(hi),bounds};
}
function integerLattice(m,deadline) {
  try { return infer(m,deadline); } catch { return null; }
}
module.exports={integerLattice};
