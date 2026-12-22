'use strict';
// Reference for reduced populations, written from the documented semantics.
// It uses neither XState nor the replica builder, so a fault in building
// messages cannot hide in both sides of a comparison.
const canon=v=>Array.isArray(v)?v.map(canon):v && typeof v==='object'?
  Object.fromEntries(Object.entries(v).sort(([a],[b])=>a<b?-1:1).map(([k,x])=>[k,canon(x)])):v;
function reference({count,child,events,parent,parentEvents=[],invariant,replyDelivery='immediate',duplicateReplies=0,lostReplies=0,awaiting},cap=Infinity) {
  const {states}=child,names=Object.keys(states),own=child.context!==undefined,delayed=replyDelivery!=='immediate';
  const holds=s=>{
    const counts=Object.fromEntries(names.map(n=>[n,0]));
    s.kids.forEach(k=>counts[k.at]++);
    const kids=own?[canon(s.kids.map(k=>({state:k.at,context:k.data})))]:[];
    if (!delayed) return own?invariant(counts,s.context,undefined,...kids):invariant(counts,s.context);
    const flying=Object.fromEntries(parent.replies.map(k=>[k,0]));
    s.kids.forEach(k=>k.box.forEach(m=>{ if (!m.copy) flying[m.type]++; }));
    return invariant(counts,s.context,flying,...kids);
  };
  function parentStep(s,type,sender,data) {
    const event=data===undefined?{type}:{type,data};
    const rule=typeof parent.on[type]==='function'?{update:parent.on[type]}:parent.on[type];
    const old=s.context,say=(kid,m)=>{ if (delayed) kid.box.push({type:m,copy:false}); else act(s,s.kids.indexOf(kid),m); };
    const reply=rule.reply?.(old,event)??null,all=rule.broadcast?.(old,event)??null;
    if (rule.update) s.context=canon(rule.update(old,event));
    if (reply!==null) say(s.kids[sender],reply);
    if (all!==null) s.kids.forEach(kid=>say(kid,all));
  }
  // The first rule whose guard accepts the child's data.
  const pick=(k,type)=>[states[k.at].on?.[type]??[]].flat().find(e=>!e.guard || e.guard(k.data,{type}));
  // One child handles one message. A state without a rule drops it.
  function act(s,i,type) {
    const e=pick(s.kids[i],type),old=s.kids[i].data;
    if (!e) return;
    s.kids[i].at=e.target;
    if (e.update) s.kids[i].data=canon(e.update(old,{type}));
    if (e.send) parentStep(s,e.send,i,e.data?.(old,{type}));
  }
  const copy=s=>({context:structuredClone(s.context),kids:s.kids.map(k=>({at:k.at,data:structuredClone(k.data),left:[...k.left],box:[...k.box]})),left:[...s.left],dup:s.dup,lose:s.lose});
  const key=(s,sort)=>{ const rows=s.kids.map(k=>JSON.stringify([k.at,k.data??null,[...k.left].sort(),replyDelivery==='unordered'?k.box.map(m=>JSON.stringify(m)).sort():k.box])); return JSON.stringify([s.context,sort?rows.sort():rows,s.left,s.dup,s.lose]); };
  let layer=[{context:canon(parent?.context??null),kids:Array.from({length:count},(_,i)=>({at:child.initial,data:canon(Array.isArray(child.context)?child.context[i]:child.context),left:[...events],box:[]})),left:[...parentEvents],dup:duplicateReplies,lose:lostReplies}];
  // An input that its child does not handle now is kept for later when
  // awaiting is given. The system rests when no message, no parent input
  // and no handled input remains.
  const useful=(kid,type)=>{ const e=pick(kid,type); return !!e && (e.target!==kid.at || e.send!==undefined ||
    !!e.update && JSON.stringify(canon(e.update(kid.data,{type})))!==JSON.stringify(kid.data)); };
  const resting=s=>!s.left.length && s.kids.every(k=>!k.box.length && !k.left.some(type=>useful(k,type)));
  const graph=new Map();
  function endless() {
    const state=new Map();
    for (const root of graph.keys()) {
      const stack=[[root,0]];
      while (stack.length) {
        const top=stack[stack.length-1],[k]=top;
        if (top[1]===0) { if (state.get(k)===2) { stack.pop(); continue; } state.set(k,1); }
        const to=graph.get(k)[top[1]++];
        if (to===undefined) { state.set(k,2); stack.pop(); }
        else if (state.get(to)===1) return true;
        else if (!state.has(to)) stack.push([to,0]);
      }
    }
    return false;
  }
  const full=new Set([key(layer[0],false)]),orbits=new Set([key(layer[0],true)]);
  for (let depth=0;layer.length;depth++) {
    if (full.size>cap) return {result:'UNKNOWN'};
    const rests=!!awaiting && layer.some(s=>resting(s) && s.kids.some(k=>awaiting.includes(k.at)));
    // One layer can hold both kinds of failure. Either is a shortest witness.
    if (layer.some(s=>!holds(s))) return {result:'FAILS',depth,...(rests?{either:true}:{})};
    if (rests) return {result:'FAILS',depth,code:'STUCK'};
    const next=[];
    for (const s of layer) {
      const moves=[];
      s.kids.forEach((kid,i)=>kid.left.forEach(type=>(!awaiting || useful(kid,type)) && moves.push(t=>{
        t.kids[i].left.splice(t.kids[i].left.indexOf(type),1);
        act(t,i,type);
      })));
      // Any waiting answer may arrive next, or only the oldest per child.
      s.kids.forEach((kid,i)=>kid.box.forEach((m,k)=>{
        if (replyDelivery==='ordered' && k>0) return;
        moves.push(t=>{ t.kids[i].box.splice(k,1); act(t,i,m.type); });
        if (s.dup) moves.push(t=>{ t.dup--; t.kids[i].box[k]={type:m.type,copy:true}; act(t,i,m.type); });
        if (s.lose && !m.copy) moves.push(t=>{ t.lose--; t.kids[i].box.splice(k,1); });
      }));
      s.left.forEach(type=>moves.push(t=>{ t.left=t.left.filter(e=>e!==type); parentStep(t,type); }));
      const from=[];
      graph.set(key(s,false),from);
      for (const move of moves) {
        const t=copy(s); move(t);
        const k=key(t,false);
        from.push(k);
        if (full.has(k)) continue;
        full.add(k); orbits.add(key(t,true)); next.push(t);
      }
    }
    layer=next;
  }
  const repeats=endless();
  if (awaiting && repeats) return {result:'UNKNOWN',code:'ENDLESS_EXCHANGE'};
  return {result:'EXHAUSTED',...(repeats?{endless:true}:{}),full:full.size,orbits:orbits.size};
}
module.exports={reference};
