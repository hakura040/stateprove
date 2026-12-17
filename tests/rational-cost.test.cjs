'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const R=require('@stateprove/smt/rational');

// Independent reduction by Euclid; deliberately use full cross products.
function reduce(n,d) {
  if (d<0n) { n=-n; d=-d; }
  let u=n<0n ? -n : n, v=d;
  while(v!==0n) [u,v]=[v,u%v];
  return {n:n/u,d:d/u};
}
const plus=(x,y)=>reduce(x.n*y.d+y.n*x.d,x.d*y.d);
const minus=(x,y)=>reduce(x.n*y.d-y.n*x.d,x.d*y.d);
const times=(x,y)=>reduce(x.n*y.n,x.d*y.d);
function compare(a,b) {
  assert.deepEqual(R.add(a,b),plus(a,b));
  assert.deepEqual(R.sub(a,b),minus(a,b));
  assert.deepEqual(R.mul(a,b),times(a,b));
  if (b.n) assert.deepEqual(R.div(a,b),reduce(a.n*b.d,a.d*b.n));
  else assert.throws(()=>R.div(a,b),/division by zero/);
  const n=a.n*b.d-b.n*a.d;
  assert.equal(R.cmp(a,b),n<0n?-1:n>0n?1:0);
}

test('exact arithmetic across integer boundaries, signs, units and cancellation',()=>{
  const values=[0n,1n,-1n];
  for(const x of [2n**26n,2n**31n,2n**53n-1n,2n**120n]) {
    for(const sign of [-1n,1n]) for(const offset of [-1n,0n,1n]) values.push(sign*(x+offset));
  }
  const qs=values.flatMap(n=>[1n,-7n,2n**67n+1n].map(d=>reduce(n,d)));
  for(const a of qs) for(const b of qs) compare(a,b);
  assert.throws(()=>R.q(0n,0n),/division by zero/);
});

test('seeded rationals and strict bounds agree with full BigInt products',()=>{
  let seed=0x31edc01;
  function next() {
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return BigInt(seed);
  }
  const operand=()=>reduce((next()-2147483648n) << (next()%64n),next()%97n+1n);
  for(let i=0;i<3000;i++) {
    const x=operand(), y=operand();
    const a=R.D(x,i%2?operand():R.ZERO);
    const b=R.D(y,i%3?operand():a.k);
    const scale=[R.ZERO,R.ONE,R.MINUS_ONE,operand()][i%4];
    compare(x,y);
    assert.deepEqual(R.dadd(a,b),{r:plus(x,y),k:plus(a.k,b.k)});
    assert.deepEqual(R.dsub(a,b),{r:minus(x,y),k:minus(a.k,b.k)});
    assert.deepEqual(R.dscale(scale,a),{r:times(scale,x),k:times(scale,a.k)});
    assert.deepEqual(R.dvalue(a,y),plus(x,times(a.k,y)));
    assert.equal(R.dcmp(R.D(x,R.MINUS_ONE),R.D(x)), -1);
    assert.equal(R.dcmp(R.D(x,R.ONE),R.D(x)), 1);
  }
});
