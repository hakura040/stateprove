'use strict';
const { Unsupported } = require('@stateprove/core');

// Only explicit schemas introduce safe-integer payloads into symbolic proofs.
function eventParameters(schema, events, reserved) {
  const result = new Map();
  if (schema === undefined) return result;
  if (!schema || typeof schema !== 'object' || Array.isArray(schema)) throw new Unsupported('Invalid eventParameters');
  for (const [event, fields] of Object.entries(schema)) {
    if (!events.has(event) || !Array.isArray(fields) || !fields.length ||
        fields.length > 16 || new Set(fields).size !== fields.length ||
        Array.from(fields).some(k => typeof k !== 'string' || !/^[A-Za-z][A-Za-z0-9_]*$/.test(k) ||
          k === 'type' || /^spOld[0-9]+$/.test(k) || k in Object.prototype || reserved.has(k))) {
      throw new Unsupported('Invalid or shadowed integer parameters for '+event);
    }
    result.set(event,new Set(fields));
  }
  return result;
}
function parameters(fields) {
  return Array.from(fields ?? [], name=>({name,type:'int'}));
}
function checkedArgs(args,fields) {
  if (typeof args!=='object' || !args || Array.isArray(args) || Object.keys(args).length!==(fields?.size??0) ||
      [...(fields??[])].some(k=>!Object.hasOwn(args,k)||!Number.isSafeInteger(args[k]))) throw Error('INVALID_ARGUMENTS');
  return Object.fromEntries([...(fields??[])].map(k=>[k,args[k]]));
}
module.exports = { eventParameters, parameters, checkedArgs };
