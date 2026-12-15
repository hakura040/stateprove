'use strict';
// No dependency on the solver, its state keys, or its reductions.
// The model and property come from the caller, never from the certificate.
function checkParallelCertificate(machines, options, certificate) {
  function requireThat(ok, reason) { if (!ok) throw new Error(reason); }
  function names(xs) {
    requireThat(Array.isArray(xs) && Array.from(xs).every(x=>typeof x==='string' && x.length) &&
      new Set(xs).size===xs.length, 'Invalid names');
    return new Set(xs);
  }
  try {
    const {forbidden=[],checkDeadlock=false}=options;
    requireThat(Array.isArray(machines) && machines.length && Array.isArray(forbidden) &&
      typeof checkDeadlock==='boolean' && (checkDeadlock || forbidden.length),'Invalid property');
    names(machines.map(m=>m.id));
    const labels=new Set();
    const tables=machines.map(m=>{
      const domain=names(m.states), alphabet=names(m.events);
      requireThat(domain.has(m.initial) && Array.isArray(m.transitions),'Invalid machine');
      const rows=new Map();
      for (const event of alphabet) labels.add(event);
      for (const t of m.transitions) {
        const key=JSON.stringify([t.from,t.event]);
        requireThat(domain.has(t.from) && domain.has(t.to) && alphabet.has(t.event) &&
          !rows.has(key),'Invalid transition');
        rows.set(key,t.to);
      }
      return {domain,alphabet,rows};
    });
    const bad=Array.from(forbidden,p=>{
      requireThat(p && [null,Object.prototype].includes(Object.getPrototypeOf(p)) &&
        Object.keys(p).length,'Invalid pattern');
      return Object.entries(p).map(([id,s])=>{
        const i=machines.findIndex(m=>m.id===id);
        requireThat(tables[i]?.domain.has(s),'Unknown state');
        return [i,s];
      });
    });
    function step(state,event) {
      if (!labels.has(event)) return null;
      const next=tables.map(({alphabet,rows},i)=>alphabet.has(event)
        ? rows.get(JSON.stringify([state[i],event])) : state[i]);
      return next.includes(undefined) ? null : next;
    }
    const violates=(state,p)=>p.every(([i,s])=>state[i]===s);
    const start=machines.map(m=>m.initial);
    const c=certificate;
    requireThat(c.version===1,'Unknown certificate version');
    if (c.result==='FAILS') {
      requireThat(Array.isArray(c.trace),'Missing trace');
      let current=start;
      for (const label of c.trace) {
        current=step(current,label);
        requireThat(current,'Disabled event');
      }
      if (c.code==='DEADLOCK') {
        requireThat(checkDeadlock && c.index===-1 && !Array.from(labels).some(e=>step(current,e)),'No deadlock');
      } else {
        requireThat(c.code==='FORBIDDEN' && Number.isSafeInteger(c.index) && c.index>=0 &&
          c.index<bad.length && violates(current,bad[c.index]),'No violation');
      }
    } else {
      requireThat(c.result==='PROVED' && Array.isArray(c.invariant),'Missing invariant');
      const set=new Set();
      for (const row of c.invariant) {
        requireThat(Array.isArray(row) && row.length===tables.length &&
          tables.every((t,i)=>t.domain.has(row[i])),'Invalid invariant row');
        const key=JSON.stringify(row);
        requireThat(!set.has(key),'Duplicate invariant row');
        set.add(key);
      }
      requireThat(set.has(JSON.stringify(start)),'Missing initial state');
      for (const row of c.invariant) {
        requireThat(!bad.some(p=>violates(row,p)),'Unsafe invariant');
        let enabled=false;
        for (const event of labels) {
          const next=step(row,event);
          if (!next) continue;
          enabled=true;
          requireThat(set.has(JSON.stringify(next)),'Invariant not closed');
        }
        requireThat(!checkDeadlock || enabled,'Deadlock in invariant');
      }
    }
    return {valid:true,result:c.result};
  } catch (e) { return {valid:false,reason:e.message}; }
}
module.exports={checkParallelCertificate};
