'use strict';
// IDs are local to one search table. Primitives, property names and
// complete subtrees share one ID space, with separate lookup tables.
function keyFactory() {
  const atoms=new Map(),nodes=new Map(),stable=new WeakMap();
  let next=1;
  function atom(value) {
    let id=atoms.get(value);
    if (id===undefined) atoms.set(value,id=next++);
    return id;
  }
  function intern(value,stack) {
    if (value===null || value===undefined || typeof value==='string' || typeof value==='boolean')
      return atom(value);
    // Map uses SameValueZero, so reserve zero for negative zero.
    if (typeof value==='number' && Number.isFinite(value)) return Object.is(value,-0)?0:atom(value);
    if (typeof value!=='object' || stack.has(value)) throw Error('UNSUPPORTED_DATA');
    const cached=stable.get(value);
    if (cached!==undefined) return cached;
    stack.add(value);
    const proto=Object.getPrototypeOf(value), array=Array.isArray(value);
    if (array ? proto!==Array.prototype : proto!==Object.prototype && proto!==null)
      throw Error('UNSUPPORTED_OBJECT');
    // Exact ordered integer tuples, not hashes. Array indexes are implicit.
    const fields=[array?0:proto?1:2];
    const keys=Reflect.ownKeys(value);
    if (array && (keys.length!==value.length+1 || keys.at(-1)!=='length')) throw Error('INVALID_KEYS');
    // A frozen wrapper may still contain mutable descendants.
    let immutable=Object.isFrozen(value);
    const length=array?value.length:keys.length;
    for (let i=0;i<length;i++) {
      const k=keys[i];
      if (typeof k!=='string' || (array && k!==String(i))) throw Error('INVALID_KEYS');
      const d=Object.getOwnPropertyDescriptor(value,k);
      if (!d?.enumerable) throw Error('INVALID_KEYS');
      if (!('value' in d)) throw Error('ACCESSOR');
      if (!array) fields.push(atom(k));
      fields.push(intern(d.value,stack));
      if (immutable && d.value!==null && typeof d.value==='object' && !stable.has(d.value))
        immutable=false;
    }
    stack.delete(value);
    const key=fields.join(',');
    let id=nodes.get(key);
    if (id===undefined) nodes.set(key,id=next++);
    if (immutable) stable.set(value,id);
    return id;
  }
  return value=>String(intern(value,new Set()));
}
module.exports={keyFactory};
