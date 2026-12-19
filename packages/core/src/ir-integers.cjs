'use strict';
// Keep the original model for execution. This view removes only a passive
// XState root and literal boolean identities from the arithmetic analysis.
function normalize(e) {
  if (!e) return null;
  if (e.kind==='UnaryExpression' && e.operator==='NOT') {
    const a=normalize(e.operand);
    if (a.kind==='Literal' && a.literalType==='bool')
      return {...a,value:!(a.value===true || a.value==='true')};
    const op=new Map([['<','>='],['<=','>'],['>','<='],['>=','<'],['==','!='],['!=','==']]).get(a.operator);
    return op && a.kind==='BinaryExpression'?{...a,operator:op}:e;
  }
  if (e.kind!=='BinaryExpression' || !['AND','OR'].includes(e.operator)) return e;
  const left=normalize(e.left);
  if (left.kind==='Literal' && left.literalType==='bool') {
    const yes=left.value===true || left.value==='true';
    return yes===(e.operator==='AND')?normalize(e.right):left;
  }
  return {...e,left,right:normalize(e.right)};
}
function condition(e) {
  const a=normalize(e);
  return a?.kind==='Literal' && a.literalType==='bool' && (a.value===true || a.value==='true')?null:a;
}
function view(m) {
  if (m.timers.length || m.values.some(v=>v.type!=='int' || v.storage!=='var') ||
      m.states.some(s=>s.entry || s.exit) ||
      m.transitions.some(t=>t.triggerKind!=='event' || t.sourceKind!=='state')) return null;
  const root=m.states.find(s=>s.name===m.initial && !s.leaf);
  const states=m.states.filter(s=>s!==root);
  if (!states.length || states.some(s=>!s.leaf || (s.parent??null)!==(root?.name??null))) return null;
  const names=new Set(states.map(s=>s.name));
  const initial=root?.initialChild??m.initial;
  if (!names.has(initial) || m.transitions.some(t=>!names.has(t.source) || (t.target && !names.has(t.target)))) return null;
  return {...m,initial,states:states.map(s=>{
    const a=root?.invariant,b=s.invariant;
    return {...s,parent:null,invariant:condition(a && b?{kind:'BinaryExpression',operator:'AND',left:a,right:b}:a||b)};
  }),transitions:m.transitions.map(t=>({...t,guard:condition(t.guard)}))};
}
function integerEvidenceIR(model,{deadline,search=true}) {
  if (Date.now()>=deadline) return null;
  const m=view(model);
  if (!m) return null;
  const lemma=require('./integer-lattice.cjs').integerLattice(m,deadline) ||
    require('./integer-box.cjs').integerBox(m,deadline) ||
    require('./integer-inputs.cjs').integerInputs(m,deadline);
  if (lemma) return {result:'NONE',lemma,expressions:'checked: inductive integer bounds'};
  if (!search) return null;
  const factory=require('./ir-stepper.cjs').createIRStepEngineFactory(model);
  const witness=require('./integer-witness.cjs').integerWitness(m,factory,deadline);
  return witness?{result:'FOUND',witness}:null;
}
module.exports={integerEvidenceIR};
