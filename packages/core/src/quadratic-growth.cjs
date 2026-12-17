'use strict';

const isName = (e,n) => e?.kind === 'NameExpression' && e.parts.length === 1 && e.parts[0] === n;
const literal = e => e?.kind === 'Literal' && e.literalType === 'int' && /^[0-9]+$/.test(e.value);
function nonnegative(e, names) {
  if (e?.kind !== 'BinaryExpression') return false;
  if (e.operator === 'AND') return nonnegative(e.left,names) && nonnegative(e.right,names);
  return e.operator === '>=' && names.some(n=>isName(e.left,n)) && literal(e.right) && String(e.right.value)==='0';
}

// A sufficient condition for unbounded growth in the mathematical model.
// Along repeated dispatches, x(n)=x0+n*d and y(n)=y0+n*x0+d*n*(n+1)/2.
// Compute the first unsafe addition on this path, not a global shortest trace.
function quadraticGrowth(M, factory, open) {
  if (open.length !== 2 || M.values.length !== 2 || M.timers.length ||
      M.states.some(s=>s.parent!=null || !s.leaf) ||
      M.transitions.some(t=>t.triggerKind !== 'event' || t.sourceKind !== 'state')) return null;
  const state = M.states.find(s=>s.name===M.initial);
  if (!state || state.entry || state.exit ||
      (state.invariant && !nonnegative(state.invariant,open))) return null;
  const initial = new Map();
  for (const v of M.values) {
    if (!open.includes(v.name) || v.storage!=='var' || v.type!=='int' ||
        !Number.isSafeInteger(v.initial?.value) || v.initial.value<0) return null;
    initial.set(v.name,BigInt(v.initial.value));
  }
  if (initial.size!==2) return null;
  for (const t of M.transitions) {
    if (t.source!==M.initial || t.kind!=='internal' || t.target!=null || t.guard ||
        t.action?.kind!=='Block' || t.action.statements.length!==2 ||
        M.events.find(e=>e.name===t.trigger)?.parameters.length!==0 ||
        M.transitions.some(u=>u!==t && u.source===t.source && u.trigger===t.trigger)) continue;
    const [a,b] = t.action.statements;
    const x=a.target, y=b.target;
    if (x===y || ![a,b].every(w=>w.kind==='AssignmentStatement' && initial.has(w.target) &&
        w.expression.kind==='BinaryExpression' && w.expression.operator==='+' &&
        isName(w.expression.left,w.target)) || !literal(a.expression.right) || !isName(b.expression.right,x)) continue;
    const d=BigInt(a.expression.right.value), x0=initial.get(x), y0=initial.get(y);
    if (d<=0n) continue;
    const counter = n => x0+n*d;
    const sum = n => y0+n*x0+d*n*(n+1n)/2n;
    const safe = BigInt(Number.MAX_SAFE_INTEGER);
    if (sum(2n)>safe) continue;
    // Only use the existing execution engine to check assignment order and
    // initial values. A prefix mismatch leaves ordinary analysis in charge.
    try {
      const session=factory.createSession();
      for (let n=0n;n<=2n;n++) {
        const r=n===0n ? session.start({}) : session.dispatch(t.trigger,{});
        const snap=session.snapshot();
        if (!r.ok || r.rejected || snap.leafState!==M.initial ||
            snap.variables[x]!==Number(counter(n)) || snap.variables[y]!==Number(sum(n))) return null;
      }
    } catch { return null; }
    let lo=2n, hi=4n;
    while (sum(hi)<=safe) hi*=2n;
    while (hi-lo>1n) {
      const mid=(lo+hi)/2n;
      if (sum(mid)>safe) hi=mid; else lo=mid;
    }
    return {event:t.trigger,counter:x,accumulator:y,increment:String(d),
      initialCounter:String(x0),initialAccumulator:String(y0),firstUnsafeDispatch:String(hi),
      replayedDispatches:2};
  }
  return null;
}
module.exports={quadraticGrowth};
