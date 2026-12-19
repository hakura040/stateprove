'use strict';
// Pure hints for ProveRun. None of the recognizers can issue a verdict.
const ref=e=>e?.kind==='NameExpression' && e.parts.length===1 ? e.parts[0] : null;
const nat=e=>e?.kind==='Literal' && e.literalType==='int' && /^\d+$/.test(e.value);

function probeFirst(M) {
  if (M.timers.length>=4 && M.timers.length<=16 &&
      M.timers.length===M.states.length && M.transitions.every(t=>t.triggerKind==='timeout')) return true;
  if (M.states.length!==1 || M.transitions.length!==1 || M.values.length!==1) return false;
  const inv=M.states[0].invariant;
  return inv?.operator==='!=' && nat(inv.right) && Number(inv.right.value)<=1024 &&
    ref(inv.left)===M.values[0].name && M.values[0].type==='int';
}

// y += a*x+b with x += d. Prefer the existing equality learner when
// the user has not already written the quadratic expression.
function hiddenSquare(M) {
  if (M.values.length!==2 || M.values.some(v=>v.type!=='int'||v.storage!=='var') ||
      M.states.length!==1 || M.timers.length) return false;
  const inv=M.states[0].invariant;
  if (!ref(inv?.left)||!ref(inv?.right)) return false;
  return M.transitions.some(t=>{
    const a=t.action?.statements;
    if (a?.length!==2) return false;
    const [y,x]=a, sum=y.expression, inc=x.expression;
    const mul=sum?.left?.right;
    return x.target!==y.target && sum?.operator==='+' && nat(sum.right) &&
      sum.left?.operator==='+' && ref(sum.left.left)===y.target &&
      mul?.operator==='*' && nat(mul.left) && ref(mul.right)===x.target &&
      inc?.operator==='+' && ref(inc.left)===x.target && nat(inc.right);
  });
}

// Abstract the sparse control graph by the entry value at each leaf.
// The existing partitioned checker proves initialization, all incoming
// steps and failure exclusion over the original encoding, including edges
// that are not in a sampled trace. On rejection fall through to IC3.
function leafCertificate(M,E,CP,and,end) {
  const n=M.states.length;
  if (n<16 || n>256 || M.timers.length || M.values.length!==1 ||
      M.values[0].type!=='int' || M.values[0].storage!=='var' ||
      M.transitions.length>2*n || E.bigStep || E.leaves.length!==n ||
      E.accel?.loops.length || end-Date.now()<500) return null;
  const name=M.values[0].name, byName=new Map();
  for (const state of M.states) {
    const a=state.entry?.statements;
    if (!state.leaf || state.parent!=null || a?.length!==1 || a[0].target!==name ||
        !nat(a[0].expression) || !Number.isSafeInteger(Number(a[0].expression.value))) return null;
    byName.set(state.name,Number(a[0].expression.value));
  }
  const s=E.conf('a');
  if (!s[name] || E.leaves.some(l=>!byName.has(l))) return null;
  const parts=E.leaves.map((l,i)=>'(=> (= '+s.leaf+' '+i+') (= '+s[name]+' '+byName.get(l)+'))');
  try {
    const deadline=Date.now()+Math.min(5500,Math.floor((end-Date.now())/2));
    const checker=new CP.Checker(E,{deadline});
    const scopes=new Map(parts.map(p=>[p,new Set(CP.byLeaf(E,p).keys())]));
    const c=checker.certificate(parts,scopes);
    if (c.ok && Date.now()<=deadline)
      return {result:'PROVED',cert:c.cert,invariant:and(parts),invariantParts:parts,
        queries:checker.queries,preds:0,lemmas:[]};
  } catch (e) {
    if (!/time|budget|unsupported/i.test(e.message)) throw e;
  }
  return null;
}
// Dense flat timer chains with a single reset. Slot certificates
// still have to pass the existing checker on the original timers.
function chain(M,E,remaining) {
  return remaining>=6000 && !E.bigStep && !E.hasReal && !E.accel?.loops.length &&
    M.timers.length>=8 && M.timers.length<=16 && M.states.length===M.timers.length+1 &&
    M.states.every(s=>s.leaf) && M.transitions.length===M.states.length &&
    M.transitions.filter(t=>t.triggerKind==='timeout').length===M.timers.length;
}
module.exports={probeFirst,hiddenSquare,leafCertificate,chain};
