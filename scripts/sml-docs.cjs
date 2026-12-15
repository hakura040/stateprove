'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const dir = path.resolve(__dirname,'../design/sml');
const read = file => fs.readFileSync(path.join(dir,file),'utf8');
const json = file => JSON.parse(read(file));
const policy = json('tests/notice-policy.json');

// Public check: no proprietary tools. Replay itself is done by verify-machines.
function checkRecords() {
  const entries = json('tests/machines.json').models;
  assert.deepEqual(Object.keys(policy).sort(),entries.map(e=>e.name).sort());
  for (const {name,model,output} of entries) {
    const contract = json('model/'+name+'.contracts.json');
    const io = json('model/'+name+'.io-manifest.json');
    const cases = json('tests/'+name+'.tests.json').cases;
    const origins = json('tests/'+name+'.origin-declarations.json').cases;
    function shippedVariables() {
      const mod = require(path.resolve(dir,'../..',output));
      const Machine = mod[name+'Machine'] || mod[name];
      const machine = new Machine();
      machine.start();
      return Object.keys(machine.v);
    }
    const vars = !model ? shippedVariables() : [...read('model/'+name+'.dpp').matchAll(/^\s*var\s+(\w+):/gm)].map(m=>m[1]);
    assert.equal(io.model,name);
    assert.deepEqual(io.entries.map(e=>e.name).sort(),vars.sort(),name+' variable inventory');
    for (const e of io.entries) {
      assert.ok(e.notes?.trim() && !/TODO/i.test(e.notes),e.ioId);
      assert.ok(e.bindings.some(b=>b.actionRef==='var:'+e.name),e.ioId);
    }
    assert.deepEqual(Object.keys(origins).sort(),cases.map(c=>c.id).sort(),name+' origins');
    for (const {sourcePath,reference} of Object.values(origins)) {
      assert.equal(sourcePath,contract.basis.path);
      assert.ok(reference && !reference.includes('..') && read(sourcePath).split(/\r?\n/).some(
        line=>line.replace(/^#+\s+/,'').split(/[:\s]/)[0]===reference),name+' '+reference);
    }
    const tested=new Set();
    for (const test of cases) {
      for (const op of test.operations) {
        if (op.expect?.code==='EVENT_UNHANDLED') tested.add(op.expect.state+'/'+op.event);
      }
    }
    for (const r of contract.rejects) {
      assert.ok(r.reason?.trim() && !/TODO/.test(r.reason),r.id);
      for (const ev of r.triggers) assert.ok(tested.has(r.state+'/'+ev),name+' missing rejection '+r.state+'/'+ev);
    }
    for (const [state,event] of policy[name]) {
      assert.ok(contract.rejects.some(r=>r.state===state && r.triggers.includes(event)),name+' '+state+'/'+event);
    }
  }
}

// The unified CLI folds repeated warnings into groups. Check totals AND identities.
function checkWarnings(name,summary,status,full) {
  const expected=policy[name];
  assert.ok(summary.ok && status.ok && full.ok && !full.errors.length);
  const groups=summary.warningGroups||[];
  const count=groups.reduce((sum,g)=>sum+g.count,summary.warnings.length);
  assert.equal(count,status.warnings,name+' grouped warning count');
  assert.equal(count,expected.length,name+' unexpected warning count');
  assert.equal(status.errors,0);
  const rows=full.warnings.map(w=>{
    assert.equal(w.code,'NOTICE_DROPPED',name);
    const match=/^(\w+) sets .* is dropped \(unhandled\) in ([\w.]+):/.exec(w.message);
    assert.ok(match,w.message);
    return [match[2],match[1]];
  });
  assert.deepEqual(rows.sort(),[...expected].sort(),name+' notice policy changed');
  console.log(name+' '+count+' expected NOTICE_DROPPED, all mapped to rejection tests');
}
module.exports={checkRecords,checkWarnings};
