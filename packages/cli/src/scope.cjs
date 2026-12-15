'use strict';
const {createHash} = require('node:crypto');

function digest(source) {
  return createHash('sha256').update(source.replace(/\r\n?/g,'\n')).digest('hex');
}

// Normalize object keys, but preserve array order within a payload.
function canonical(value) {
  if (Array.isArray(value)) return value.map(canonical);
  if (!value || typeof value!=='object') return value;
  return Object.fromEntries(Object.keys(value).sort().map(key=>[key,canonical(value[key])]));
}

function ordered(values) {
  if (values===undefined) return undefined;
  if (!Array.isArray(values)) throw Error('INVALID_DOMAIN');
  return values.map(canonical).sort((a,b)=>{
    const x=JSON.stringify(a), y=JSON.stringify(b);
    return x<y ? -1 : x>y ? 1 : 0;
  });
}

function domain(report) {
  const c=report.coverage;
  if (!c) return undefined;
  return {
    events:ordered(report.inferred?.events), types:ordered(c.eventTypes),
    properties:ordered(c.properties), assumptions:ordered(c.assumptions),
    weakFairness:ordered(c.weakFairness), strongFairness:ordered(c.strongFairness),
    eventDomain:c.eventDomain, eventCount:c.eventCount, waitForInput:c.waitForInput,
    minEventDelayMs:c.minEventDelayMs, timeResolutionMs:c.timeResolutionMs,
    asyncBehavior:c.asyncBehavior, invocations:ordered(c.invocations)
  };
}

module.exports={digest,ordered,domain};
