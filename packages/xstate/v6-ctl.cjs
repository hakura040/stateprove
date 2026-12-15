'use strict';
// Evaluate state formulas on the total, closed input graph.
module.exports=function ctl(nodes,formula,predicate) {
  function evaluate(f) {
    if (typeof f==='function') return nodes.map(n=>predicate(f,n.state));
    if (!Array.isArray(f)) throw Error('INVALID_CTL');
    const [op,left,right]=f;
    const binary=['and','or','AU','EU'].includes(op);
    if (f.length!==(binary?3:2)) throw Error('INVALID_CTL');
    const a=evaluate(left), b=binary && evaluate(right);
    if (op==='not') return a.map(v=>!v);
    if (op==='and') return a.map((v,i)=>v && b[i]);
    if (op==='or') return a.map((v,i)=>v || b[i]);
    if (typeof op!=='string' || !/^[AE][XFGU]$/.test(op)) throw Error('INVALID_CTL');
    const quantifier=op[0]==='A'?'every':'some';
    const pre=(i,set)=>nodes[i].edges[quantifier](e=>set[e.to]);
    if (op[1]==='X') return nodes.map((_,i)=>pre(i,a));
    // Greatest fixed point for G, least fixed point for F and strong U.
    let set=b || a;
    for (;;) {
      const next=set.map((_,i)=>op[1]==='G' ? a[i] && pre(i,set)
        : b ? b[i] || (a[i] && pre(i,set)) : a[i] || pre(i,set));
      if (next.every((v,i)=>v===set[i])) return next;
      set=next;
    }
  }
  return evaluate(formula)[0];
};
