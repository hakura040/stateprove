'use strict';
// What a decision procedure promises: sat comes with a model that satisfies
// every assertion, unsat means no assignment exists (and its certificate
// checks), push/pop restore earlier answers. Random integer problems over a
// small box are decided by brute force; real problems are compared with Z3
// when it is installed.
const test=require('node:test');
const assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const {runText}=require('@stateprove/smt');
const {checkProof}=require('@stateprove/smt/check-unsat');
function rng(seed){let s=seed>>>0||1;return()=>{s^=s<<13;s>>>=0;s^=s>>>17;s^=s<<5;s>>>=0;return s/4294967296;};}
const V=['x','y','z'],B=['p','q'],LO=-4,HI=4;
// Terms and formulas as [smt text, evaluator(env)] pairs; ints are BigInt.
function gen(seed,{nonlinear=false}={}){
  const r=rng(seed),pick=a=>a[Math.floor(r()*a.length)],int=(lo,hi)=>lo+Math.floor(r()*(hi-lo+1));
  const lit=k=>k<0?['(- '+(-k)+')',()=>BigInt(k)]:[String(k),()=>BigInt(k)];
  const emod=(a,c)=>{const m=a%c;return m<0n?m+(c<0n?-c:c):m;};
  const ediv=(a,c)=>(a-emod(a,c))/c;
  function term(d){
    const c=r();
    if(d<=0||c<0.3){if(r()<0.75){const v=pick(V);return [v,e=>e[v]];}return lit(int(-5,5));}
    if(c<0.55){const a=term(d-1),b=term(d-1);return ['(+ '+a[0]+' '+b[0]+')',e=>a[1](e)+b[1](e)];}
    if(c<0.7){const a=term(d-1),b=term(d-1);return ['(- '+a[0]+' '+b[0]+')',e=>a[1](e)-b[1](e)];}
    if(c<0.8){const k=int(-3,3),a=term(d-1);return ['(* '+lit(k)[0]+' '+a[0]+')',e=>BigInt(k)*a[1](e)];}
    if(c<0.86){const k=pick([2,3,-2,4]),a=term(d-1);return ['(mod '+a[0]+' '+lit(k)[0]+')',e=>emod(a[1](e),BigInt(k))];}
    if(c<0.9){const k=pick([2,3,-3]),a=term(d-1);return ['(div '+a[0]+' '+lit(k)[0]+')',e=>ediv(a[1](e),BigInt(k))];}
    if(c<0.95||!nonlinear){const f=form(d-1),a=term(d-1),b=term(d-1);return ['(ite '+f[0]+' '+a[0]+' '+b[0]+')',e=>f[1](e)?a[1](e):b[1](e)];}
    const a=term(d-1),b=term(d-1);return ['(* '+a[0]+' '+b[0]+')',e=>a[1](e)*b[1](e)];
  }
  function form(d){
    const c=r();
    if(d<=0||c<0.45){
      if(r()<0.15){const p=pick(B);return [p,e=>e[p]];}
      const op=pick(['<','<=','>','>=','=','distinct']),a=term(2),b=term(1);
      const f={'<':(x,y)=>x<y,'<=':(x,y)=>x<=y,'>':(x,y)=>x>y,'>=':(x,y)=>x>=y,'=':(x,y)=>x===y,'distinct':(x,y)=>x!==y}[op];
      return ['('+op+' '+a[0]+' '+b[0]+')',e=>f(a[1](e),b[1](e))];
    }
    if(c<0.65){const k=int(2,3),fs=Array.from({length:k},()=>form(d-1));return ['(and '+fs.map(f=>f[0]).join(' ')+')',e=>fs.every(f=>f[1](e))];}
    if(c<0.82){const k=int(2,3),fs=Array.from({length:k},()=>form(d-1));return ['(or '+fs.map(f=>f[0]).join(' ')+')',e=>fs.some(f=>f[1](e))];}
    if(c<0.9){const f=form(d-1);return ['(not '+f[0]+')',e=>!f[1](e)];}
    if(c<0.95){const a=form(d-1),b=form(d-1);return ['(=> '+a[0]+' '+b[0]+')',e=>!a[1](e)||b[1](e)];}
    const a=form(d-1),b=form(d-1);return ['(= '+a[0]+' '+b[0]+')',e=>a[1](e)===b[1](e)];
  }
  const groups=[Array.from({length:int(1,3)},()=>form(3)),Array.from({length:int(1,2)},()=>form(2))];
  return {groups};
}
const head=()=>V.map(v=>'(declare-const '+v+' Int)').join('')+B.map(b=>'(declare-const '+b+' Bool)').join('')+V.map(v=>'(assert (<= '+LO+' '+v+' '+HI+'))').join('').replace(/-4/g,'(- 4)');
function brute(fs){
  for(let x=LO;x<=HI;x++)for(let y=LO;y<=HI;y++)for(let z=LO;z<=HI;z++)for(const p of [false,true])for(const q of [false,true]){
    const e={x:BigInt(x),y:BigInt(y),z:BigInt(z),p,q};if(fs.every(f=>f[1](e)))return e;}
  return null;
}
// The script: the first group, check; push, the second group, check; pop, check.
function script(g){
  return head()+g.groups[0].map(f=>'(assert '+f[0]+')').join('')+'(check-sat)(push 1)'+g.groups[1].map(f=>'(assert '+f[0]+')').join('')+'(check-sat)(pop 1)(check-sat)';
}
function expected(g){
  const a=brute(g.groups[0])?'sat':'unsat',b=brute([...g.groups[0],...g.groups[1]])?'sat':'unsat';return [a,b,a];
}

function modelEnv(m) {
  const e={};
  for (const v of V) { const q=m.get(v); e[v]=q?q.n/q.d:0n; assert.ok(!q||q.d===1n,'integer '+v); }
  for (const b of B) { const q=m.get(b); e[b]=q===true||q==='true'||Boolean(q&&q.n===1n); }
  return e;
}
function decide(seeds,nonlinear) {
  const tally={unknown:0,sat:0,unsat:0,certificates:0};
  for (let seed=1;seed<=seeds;seed++) {
    const g=gen(seed,{nonlinear}),text=script(g),want=expected(g);
    const got=runText(text,{deadline:Date.now()+5000}).answers;
    for (let i=0;i<3;i++) {
      if (got[i]==='unknown') { tally.unknown++; continue; }
      assert.equal(got[i],want[i],'seed '+seed+' check '+i+'\n'+text);
      tally[got[i]]++;
    }
    const one=head()+g.groups[0].map(f=>'(assert '+f[0]+')').join('')+'(check-sat)';
    const R=runText(one,{proof:true,deadline:Date.now()+5000});
    if (R.answers[0]==='sat') assert.ok(g.groups[0].every(f=>f[1](modelEnv(R.solver.model()))),'model of seed '+seed+'\n'+one);
    if (R.answers[0]==='unsat') {
      assert.equal(checkProof(R.solver.proofData(),{assumptions:[]}).ok,true,'certificate of seed '+seed+'\n'+one);
      tally.certificates++;
    }
  }
  return tally;
}
test('linear integer answers, models and certificates agree with brute force',()=>{
  const t=decide(800,false);
  assert.equal(t.unknown,0);
  assert.ok(t.sat>=200&&t.unsat>=100&&t.certificates>=30,JSON.stringify(t));
});
test('products of variables never give a wrong answer',()=>{
  const t=decide(300,true);
  assert.ok(t.unknown<=t.sat/10,JSON.stringify(t));
});
let z3=null;
try { execFileSync('z3',['-version'],{stdio:'ignore'}); z3='z3'; } catch {}
test('linear real answers agree with Z3',{skip:z3?false:'z3 is not installed'},()=>{
  const r0=seed=>{let s=seed>>>0||1;return()=>{s^=s<<13;s>>>=0;s^=s>>>17;s^=s<<5;s>>>=0;return s/4294967296;};};
  const realProblem=seed=>{
    const r=r0(seed),pick=a=>a[Math.floor(r()*a.length)],int=(lo,hi)=>lo+Math.floor(r()*(hi-lo+1));
    const num=()=>{const n=int(-7,7),d=pick([1,1,2,3]);const v=d>1?'(/ '+Math.abs(n)+'.0 '+d+'.0)':Math.abs(n)+'.0';return n<0?'(- '+v+')':v;};
    const term=d=>{const c=r();if(d<=0||c<0.35)return r()<0.7?pick(['a','b','c']):num();if(c<0.6)return '(+ '+term(d-1)+' '+term(d-1)+')';
      if(c<0.75)return '(- '+term(d-1)+' '+term(d-1)+')';if(c<0.9)return '(* '+num()+' '+term(d-1)+')';return '(ite '+form(d-1)+' '+term(d-1)+' '+term(d-1)+')';};
    const form=d=>{const c=r();if(d<=0||c<0.5)return '('+pick(['<','<=','>','>=','=','distinct'])+' '+term(2)+' '+term(1)+')';
      if(c<0.7)return '(and '+form(d-1)+' '+form(d-1)+')';if(c<0.88)return '(or '+form(d-1)+' '+form(d-1)+')';return '(not '+form(d-1)+')';};
    return '(declare-const a Real)(declare-const b Real)(declare-const c Real)'+Array.from({length:int(2,5)},()=>'(assert '+form(3)+')').join('')+'(check-sat)';
  };
  const tally={};
  for (let seed=1;seed<=300;seed++) {
    const q=realProblem(seed);
    const want=execFileSync(z3,['-in','-T:10'],{input:'(set-logic QF_LRA)'+q,encoding:'utf8'}).trim();
    const got=runText(q,{deadline:Date.now()+5000}).answers[0];
    tally[want]=(tally[want]||0)+1;
    if (got!=='unknown') assert.equal(got,want,'seed '+seed+'\n'+q);
  }
  assert.ok(tally.sat>50&&tally.unsat>20,JSON.stringify(tally));
});
