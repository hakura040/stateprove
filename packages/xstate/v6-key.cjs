'use strict';
// Intern subtrees, including timer order, generations and unhandled effects.
// Preserve object enumeration order: a transition can observe it.
function keyFactory() {
  const table = new Map();
  function intern(value, stack) {
    if (value===null || typeof value==='string' || typeof value==='boolean') return value;
    if (value===undefined) return ['undefined'];
    if (typeof value==='number' && Number.isFinite(value)) return Object.is(value,-0) ? ['-0'] : value;
    if (typeof value!=='object' || stack.has(value)) throw Error('UNSUPPORTED_DATA');
    stack.add(value);
    const proto=Object.getPrototypeOf(value);
    const array=Array.isArray(value);
    if (array ? proto!==Array.prototype : proto!==Object.prototype && proto!==null) throw Error('UNSUPPORTED_OBJECT');
    const keys=Object.keys(value);
    if (Reflect.ownKeys(value).length!==keys.length+Number(array) ||
        (array && (value.length!==keys.length || keys.some((k,i)=>k!==String(i))))) throw Error('INVALID_KEYS');
    const fields=keys.map(k=>{
      const d=Object.getOwnPropertyDescriptor(value,k);
      if (!('value' in d)) throw Error('ACCESSOR');
      return [k,intern(d.value,stack)];
    });
    stack.delete(value);
    const key=JSON.stringify([array?'array':proto?'object':'dictionary',fields]);
    if (!table.has(key)) table.set(key,table.size);
    return ['ref',table.get(key)];
  }
  return value=>JSON.stringify(intern(value,new Set()));
}
module.exports={keyFactory};
