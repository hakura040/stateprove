'use strict';
const test=require('node:test');
const assert=require('node:assert/strict');
const {certifyParallel:certify,checkParallelCertificate:check,proveParallelIC3}=require('@stateprove/core');
const pair=['a','b'].map(id=>({id,states:['off','on'],initial:'off',events:['go'],
  transitions:[{event:'go',from:'off',to:'on'}]}));
const safe={forbidden:[{a:'on',b:'off'}]},bad={forbidden:[{a:'on'}]};
test('check the unreduced product, not the claimed solver verdict',()=>{
  const c=JSON.parse(JSON.stringify(certify(pair,safe,proveParallelIC3(pair,safe)).certificate));
  assert.deepEqual(check(pair,safe,c),{valid:true,result:'PROVED'});
  assert.equal(check(pair,bad,c).valid,false);
  for (const invariant of [c.invariant.slice(1),[c.invariant[0]],[...c.invariant,['on','off']]]) {
    assert.equal(check(pair,safe,{...c,invariant}).valid,false);
  }
  assert.equal(certify(pair,{...safe,maxCertificateStates:1}).code,'CERTIFICATE_LIMIT');
  assert.equal(certify(pair,bad,{result:'PROVED'}).code,'CERTIFICATE_REJECTED');
  assert.equal(check(pair,safe,{result:'UNKNOWN'}).valid,false);
});
test('recheck exact labels, enabledness, property index and deadlock',()=>{
  for(const options of [bad,{checkDeadlock:true}]){
    const c=certify(pair,options).certificate;
    assert.equal(check(pair,options,c).valid,true);
    for (const trace of [[],['no'],['go','go']]) assert.equal(check(pair,options,{...c,trace}).valid,false);
    assert.equal(check([pair[0],{...pair[1],transitions:[]}],options,c).valid,false);
    assert.equal(check(pair,options,{...c,index:5}).valid,false);
  }
});
