'use strict';
// Input is the trusted benchmark corpus. No machine, state or event name
// is interpolated into a solver language. One enabled row = one atomic step.
function encode({machines,forbidden}) {
  const vars=machines.map((_,i)=>'v'+i);
  const rank=(i,s)=>machines[i].states.indexOf(s);
  const initial=machines.map((m,i)=>rank(i,m.initial));
  const bad=forbidden.map(p=>Object.entries(p).map(([id,s])=>{
    const i=machines.findIndex(m=>m.id===id);
    return [i,rank(i,s)];
  }));
  const rules=[];
  for (const event of new Set(machines.flatMap(m=>m.events))) {
    let rows=[[]];
    machines.forEach((m,i)=>{
      if (!m.events.includes(event)) return;
      const choices=m.transitions.filter(t=>t.event===event);
      if (rules.length+rows.length*choices.length>4096) throw Error('Rule limit');
      rows=rows.flatMap(row=>choices.map(t=>[...row,[i,rank(i,t.from),rank(i,t.to)]]));
    });
    rules.push(...rows);
  }
  return {vars,initial,bad,rules};
}

function horn({vars,initial,bad,rules}) {
  const pred=xs=>'(R '+xs.join(' ')+')';
  const quant='(assert (forall ('+vars.map(x=>'('+x+' Int)').join(' ')+') ';
  const lines=['(set-logic HORN)','(declare-fun R ('+vars.map(()=>'Int').join(' ')+') Bool)',
    '(assert '+pred(initial)+')'];
  function clause(row,head) {
    const guard=row.map(([i,n])=>'(= '+vars[i]+' '+n+')').join(' ');
    lines.push(quant+'(=> (and '+pred(vars)+' '+guard+') '+head+')))');
  }
  for (const rule of rules) {
    const next=vars.slice();
    for (const [i,,n] of rule) next[i]=n;
    clause(rule,pred(next));
  }
  for(const p of bad) clause(p,'false');
  return lines.concat('(check-sat)','').join('\n');
}

function btor({vars,initial,bad,rules}) {
  const lines=[];
  function op(s) { const id=lines.length+1; lines.push(id+' '+s); return id; }
  const bool=op('sort bitvec 1');
  const high=Math.max(...initial,...rules.flatMap(r=>r.flatMap(([,a,b])=>[a,b])),
    ...bad.flatMap(r=>r.map(([,a])=>a)));
  const word=op('sort bitvec '+Math.max(1,Math.ceil(Math.log2(high+1))));
  const select=op('sort bitvec '+Math.max(1,Math.ceil(Math.log2(rules.length))));
  const constants=Array.from({length:high+1},(_,i)=>op('constd '+word+' '+i));
  const states=vars.map(x=>op('state '+word+' '+x));
  states.forEach((x,i)=>op('init '+word+' '+x+' '+constants[initial[i]]));
  const choice=op('input '+select+' choice');
  const next=states.slice();
  const test=([i,n])=>op('eq '+bool+' '+states[i]+' '+constants[n]);
  const and=(a,b)=>op('and '+bool+' '+a+' '+b);
  rules.forEach((rule,j)=>{
    const match=op('eq '+bool+' '+choice+' '+op('constd '+select+' '+j));
    const guard=rule.map(test).reduce(and,match);
    for (const [i,,n] of rule) next[i]=op('ite '+word+' '+guard+' '+constants[n]+' '+next[i]);
  });
  states.forEach((x,i)=>op('next '+word+' '+x+' '+next[i]));
  const violation=bad.map(p=>p.map(test).reduce(and)).reduce((a,b)=>op('or '+bool+' '+a+' '+b));
  op('bad '+violation);
  return lines.join('\n')+'\n';
}
function tla({vars,initial,bad,rules}) {
  const and=' /\\ ', or=' \\/ ';
  const test=([i,n])=>vars[i]+' = '+n;
  const lines=['---- MODULE Model ----','EXTENDS Integers','VARIABLES',
    vars.map(x=>' \\* @type: Int;\n '+x).join(',\n'),
    'Init == '+initial.map((n,i)=>test([i,n])).join(and),'Next =='];
  for (const rule of rules) {
    const next=vars.slice();
    for (const [i,,n] of rule) next[i]=n;
    lines.push(or+rule.map(test).concat(vars.map((x,i)=>x+"' = "+next[i])).join(and));
  }
  lines.push(or+'UNCHANGED <<'+vars.join(',')+'>>',
    'Inv == ~('+bad.map(p=>'('+p.map(test).join(and)+')').join(or)+')','====');
  return lines.join('\n')+'\n';
}
module.exports={encode,horn,btor,tla};
