'use strict';
const fs = require('node:fs');
const { createHash } = require('node:crypto');
const { replayExploration } = require('@stateprove/xstate');

function digest(data) {
  return createHash('sha256').update(data).digest('hex');
}
function bundle(file, options, property, result) {
  if (!result.trace || result.result !== 'FAILS') throw new Error('A failing exploration trace is required');
  const payload = {
    version: 1, source: digest(fs.readFileSync(file)), options, property,
    code: result.code, cycleStart: result.cycleStart, trace: result.trace,
  };
  return { payload, sha256: digest(JSON.stringify(payload)) };
}

function verifyTrace(file, json, io) {
  const { payload: p, sha256 } = JSON.parse(fs.readFileSync(json, 'utf8'));
  if (p?.version !== 1 || sha256 !== digest(JSON.stringify(p)) ||
      p.source !== digest(fs.readFileSync(file))) throw new Error('Trace or source checksum mismatch');
  if (!Array.isArray(p.options?.events) || !p.code || p.code === 'TARGET_REACHED') {
    throw new Error('Invalid counterexample metadata');
  }
  const options = { ...p.options, expectedCode: p.code, cycleStart: p.cycleStart };
  if (p.property) {
    const { evalExpr } = require('@stateprove/core/ir-stepper');
    const expression = require('@stateprove/xstate').parseExpr(p.property);
    options.invariant = s => evalExpr(expression, { vars: s.context, inputs: {}, consts: {}, params: {} });
  }
  const machine = /\.m?ts$/.test(file) ? require('./typed-machine.cjs').loadTypedMachine(file, options.events) : require(file);
  const replay = replayExploration(machine, p.trace, options);
  io.stdout.write(JSON.stringify({ code: p.code, matched: replay.matched, mismatchAt: replay.mismatchAt }) + '\n');
  return replay.matched ? 0 : 1;
}
module.exports = { bundle, verifyTrace };
