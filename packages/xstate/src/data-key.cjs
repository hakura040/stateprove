'use strict';
// Tag values so an object cannot collide with a number sentinel or an array.
function dataKey(value, seen = new Set()) {
  if (value === null || typeof value === 'boolean' || typeof value === 'string') return value;
  if (Number.isSafeInteger(value)) return Object.is(value, -0) ? ['-0'] : value;
  if (typeof value !== 'object' || seen.has(value)) throw new Error('Expected a plain data tree');
  seen.add(value);
  const array = Array.isArray(value);
  const keys = Object.keys(value);
  if (Object.getPrototypeOf(value) !== (array ? Array.prototype : Object.prototype) ||
      Reflect.ownKeys(value).length !== keys.length + Number(array) ||
      (array && (keys.length !== value.length || keys.some((k, i) => k !== String(i))))) {
    throw new Error('Expected a dense array or plain object');
  }
  return [array ? 'array' : 'object', keys.map(key => {
    const descriptor = Object.getOwnPropertyDescriptor(value, key);
    if (!('value' in descriptor)) throw new Error('Accessors are unsupported');
    return [key, dataKey(descriptor.value, seen)];
  })];
}

module.exports = { dataKey };
