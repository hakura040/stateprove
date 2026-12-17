'use strict';

// Explore a bounded set of disjuncts lazily, including negated comparisons.
// An unsupported disjunct can be skipped, but never drop a conjunct.
const inverse = new Map([['<','>='],['<=','>'],['>','<='],['>=','<'],['==','!='],['!=','==']]);
function* branches(expr) {
  const tasks = [{todo:[[expr,false]],atoms:[]}];
  for (let fuel=256; tasks.length && fuel>0;) {
    const {todo,atoms}=tasks.pop();
    let valid=true;
    while (todo.length && valid) {
      if (--fuel<0) return;
      const [n,neg]=todo.pop();
      if (n.kind==='Literal' && n.literalType==='bool') {
        valid=(String(n.value)==='true')!==neg;
      } else if (n.kind==='UnaryExpression' && n.operator==='NOT') {
        todo.push([n.operand,!neg]);
      } else if (n.kind==='BinaryExpression') {
        if (n.operator==='AND' || n.operator==='OR') {
          if ((n.operator==='OR')!==neg) {
            tasks.push({todo:[...todo,[n.right,neg]],atoms:[...atoms]});
          } else todo.push([n.right,neg]);
          todo.push([n.left,neg]);
        } else {
          const operator=neg?inverse.get(n.operator):n.operator;
          if (!inverse.has(operator)) valid=false;
          else if (operator==='!=') {
            tasks.push({todo:[...todo],atoms:[...atoms,{...n,operator:'>'}]});
            atoms.push({...n,operator:'<'});
          } else atoms.push({...n,operator});
        }
      } else valid=false;
    }
    if (valid) yield atoms;
  }
}

// Each occurrence of an event gets distinct symbols, numbered from the
// end of the path so prepending a predecessor never renames existing rows.
const slot=(step,key)=>'\0'+step+':'+key;
const MAX=BigInt(Number.MAX_SAFE_INTEGER);
function* argumentsFor(path,events,needed,initial,deadline) {
  const keys=[];
  const params=path.map((event,i)=>events.get(event).map(({name})=>{
    const key=slot(path.length-1-i,name);
    keys.push(key);
    return [name,key];
  }));
  if (keys.length>8) return;
  const values=new Map(initial);
  const rows=[...needed.values()];
  let fuel=256;
  function* visit(i) {
    if (--fuel<0 || Date.now()>=deadline) return;
    const candidates=new Set();
    for (const {terms,bound} of rows) {
      let rest=bound, factor=0n, pending=false;
      for (const [key,k] of terms) {
        const value=values.get(key);
        if (Number.isSafeInteger(value)) rest-=BigInt(k)*BigInt(value);
        else if (key===keys[i]) factor=BigInt(k);
        else pending=true;
      }
      if (pending) continue;
      if (!factor) {
        if (rest<0n) return;
      } else {
        const q=rest/factor;
        for (const v of [q,q-1n,q+1n]) if (v>=-MAX && v<=MAX) candidates.add(Number(v));
      }
    }
    if (i===keys.length) {
      yield path.map((event,j)=>params[j].length ? {kind:'dispatch',event,
        arguments:Object.fromEntries(params[j].map(([n,k])=>[n,values.get(k)]))} : event);
      return;
    }
    for (const n of [0,1,-1,Number.MAX_SAFE_INTEGER,Number.MIN_SAFE_INTEGER]) candidates.add(n);
    for (const n of candidates) {
      if (fuel<=0 || Date.now()>=deadline) break;
      values.set(keys[i],n);
      yield* visit(i+1);
      values.delete(keys[i]);
    }
  }
  yield* visit(0);
}
module.exports={branches,slot,argumentsFor};
