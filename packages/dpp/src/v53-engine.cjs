/* V53 engine browser bundle: shared V53 core modules with browser adapters. Updated by build-local.cjs. */
(function(){

const __te=new TextEncoder(),__td=new TextDecoder();
class Buffer extends Uint8Array{
 static from(v,enc){if(typeof v==='string'){const b=__te.encode(v);const o=new Buffer(b.length);o.set(b);return o}const a=Uint8Array.from(v);const o=new Buffer(a.length);o.set(a);return o}
 static byteLength(s){return __te.encode(String(s)).length}
 static allocUnsafe(n){return new Buffer(n)}
 static alloc(n){return new Buffer(n)}
 static isBuffer(x){return x instanceof Buffer}
 compare(o){const n=Math.min(this.length,o.length);for(let i=0;i<n;i++){if(this[i]!==o[i])return this[i]<o[i]?-1:1}return this.length===o.length?0:this.length<o.length?-1:1}
 equals(o){return this.compare(o)===0}
 _dv(){return new DataView(this.buffer,this.byteOffset,this.byteLength)}
 writeUInt32BE(v,o){this._dv().setUint32(o,v,false);return o+4}
 writeDoubleBE(v,o){this._dv().setFloat64(o,v,false);return o+8}
 writeBigUInt64BE(v,o){this._dv().setBigUint64(o,v,false);return o+8}
 writeBigInt64BE(v,o){this._dv().setBigInt64(o,v,false);return o+8}
 toString(enc){if(enc==='hex'){let s='';for(let i=0;i<this.length;i++)s+=this[i].toString(16).padStart(2,'0');return s}return __td.decode(this)}
}
const __nodeStub={readFileSync(){throw new Error('ファイル読込はブラウザでは使えません')},readdirSync(){return[]},existsSync(){return false},realpathSync(p){return p},statSync(){throw new Error('stat不可')}};
const __path={sep:'/',join:(...a)=>a.join('/').replace(/\/+/g,'/'),resolve:(...a)=>a.join('/'),relative:(a,b)=>b.startsWith(a+'/')?b.slice(a.length+1):b,dirname:p=>p.replace(/\/[^/]*$/,''),basename:p=>p.replace(/^.*\//,''),isAbsolute:p=>p.startsWith('/'),normalize:p=>p};

const __defs={
"./canonical.cjs":function(module,exports,require){
'use strict';

const TAG = Object.freeze({ FALSE: 0x01, TRUE: 0x02, INT: 0x03, REAL: 0x04, STRING: 0x05, ENUM: 0x06, DURATION: 0x07, RECORD: 0x20, SEQUENCE: 0x21 });
const MAX_BYTES = 50 * 1024 * 1024;

class CanonicalError extends Error {
  constructor(code, message) { super(message); this.name = 'CanonicalError'; this.code = code; }
}

const record = (schema, fields) => Object.freeze({ canonicalKind: 'record', schema, fields: Object.freeze(fields) });
const sequence = (values) => Object.freeze({ canonicalKind: 'sequence', values: Object.freeze(values) });
const typed = (type, value) => Object.freeze({ canonicalKind: 'typed', type, value });

function strictUtf8(value) { utf8Length(value); return Buffer.from(value, 'utf8'); }

// Plan and validate the entire output before allocating payload buffers.
// Iterative traversal also avoids a host call-stack limit for nested containers.
function encode(value, options = {}) {
  const limit = options.maxBytes ?? MAX_BYTES;
  if (!Number.isSafeInteger(limit) || limit < 0) throw new CanonicalError('RESOURCE_CANONICAL_BYTES', '正準データの上限が不正です。');
  const plan = []; let length = 0;
  const reserve = size => {
    if (size > limit - length) throw new CanonicalError('RESOURCE_CANONICAL_BYTES', '正準データが上限' + limit + 'バイトを超えています。');
    length += size;
  };
  const header = (tag, size) => { reserve(5); const part = { kind: 'header', tag, size }; plan.push(part); return part; };
  const string = text => {
    const size = utf8Length(text); reserve(5 + size);
    plan.push({ kind: 'header', tag: TAG.STRING, size }, { kind: 'string', value: text });
  };
  const scalar = (type, raw) => {
    if (type === 'string') { string(raw); return; }
    if (type === 'bool') {
      if (typeof raw !== 'boolean') throw new CanonicalError('CANONICAL_INVALID_VALUE', 'bool値ではありません。');
      header(raw ? TAG.TRUE : TAG.FALSE, 0); return;
    }
    if (type === 'int' || type === 'duration' || type === 'real') {
      const valid = type === 'real' ? Number.isFinite(raw) : Number.isSafeInteger(raw) && (type !== 'duration' || raw >= 0);
      if (!valid) throw new CanonicalError('CANONICAL_INVALID_VALUE', type + 'の値が範囲外です。');
      reserve(13); plan.push({ kind: 'header', tag: type === 'real' ? TAG.REAL : type === 'int' ? TAG.INT : TAG.DURATION, size: 8 }, { kind: type, value: Object.is(raw, -0) ? 0 : raw }); return;
    }
    if (typeof type !== 'string' || typeof raw !== 'string') throw new CanonicalError('CANONICAL_INVALID_VALUE', 'enum型または列挙子が文字列ではありません。');
    const begin = length, part = header(TAG.ENUM, 0); string(type); string(raw); part.size = length - begin - 5;
  };
  const active = new Set(), stack = [{ value }];
  while (stack.length) {
    const frame = stack[stack.length - 1];
    if (frame.children) {
      if (frame.index < frame.children.length) { stack.push({ value: frame.children[frame.index++] }); continue; }
      frame.header.size = length - frame.begin - 5; active.delete(frame.value); stack.pop(); continue;
    }
    const item = frame.value;
    if (item?.canonicalKind === 'record' || item?.canonicalKind === 'sequence') {
      if (active.has(item)) throw new CanonicalError('CANONICAL_INVALID_VALUE', '循環参照を正準化できません。');
      const children = item.canonicalKind === 'record' ? item.fields : item.values;
      if (!Array.isArray(children) || children.length > 0xffffffff) throw new CanonicalError('CANONICAL_LENGTH', 'コンテナの要素列が不正です。');
      active.add(item); frame.begin = length; frame.header = header(item.canonicalKind === 'record' ? TAG.RECORD : TAG.SEQUENCE, 0);
      if (item.canonicalKind === 'record') string(item.schema);
      reserve(4); plan.push({ kind: 'count', value: children.length });
      frame.children = children; frame.index = 0; continue;
    }
    if (item?.canonicalKind === 'typed') scalar(item.type, item.value);
    else if (typeof item === 'boolean') scalar('bool', item);
    else if (typeof item === 'string') scalar('string', item);
    else if (typeof item === 'number') scalar(Number.isSafeInteger(item) ? 'int' : 'real', item);
    else throw new CanonicalError('CANONICAL_INVALID_VALUE', '正準化できない値です: ' + typeof item);
    stack.pop();
  }
  try {
    const output = Buffer.allocUnsafe(length); let offset = 0;
    for (const part of plan) {
      if (part.kind === 'header') { output[offset++] = part.tag; output.writeUInt32BE(part.size, offset); offset += 4; }
      else if (part.kind === 'count') { output.writeUInt32BE(part.value, offset); offset += 4; }
      else if (part.kind === 'string') { const bytes = Buffer.from(part.value, 'utf8'); output.set(bytes, offset); offset += bytes.length; }
      else { if (part.kind === 'real') output.writeDoubleBE(part.value, offset); else if (part.kind === 'duration') output.writeBigUInt64BE(BigInt(part.value), offset); else output.writeBigInt64BE(BigInt(part.value), offset); offset += 8; }
    }
    return output;
  } catch (error) {
    if (error instanceof RangeError) throw new CanonicalError('RESOURCE_CANONICAL_BYTES', '正準データのメモリを確保できません。');
    throw error;
  }
}

function utf8Length(value) {
  if (typeof value !== 'string') throw new CanonicalError('CANONICAL_STRING', '文字列ではありません。');
  let length = 0;
  for (let i = 0; i < value.length; i++) {
    const code = value.charCodeAt(i);
    if (code >= 0xd800 && code <= 0xdbff) {
      const next = value.charCodeAt(++i);
      if (!(next >= 0xdc00 && next <= 0xdfff)) throw new CanonicalError('CANONICAL_STRING', '孤立サロゲートを符号化できません。');
      length += 4;
    } else if (code >= 0xdc00 && code <= 0xdfff) throw new CanonicalError('CANONICAL_STRING', '孤立サロゲートを符号化できません。');
    else length += code < 0x80 ? 1 : code < 0x800 ? 2 : 3;
  }
  return length;
}
function sha256(bytes) {
  const input = Uint8Array.from(bytes); const bitLength = BigInt(input.length) * 8n;
  const paddedLength = Math.ceil((input.length + 9) / 64) * 64; const data = new Uint8Array(paddedLength); data.set(input); data[input.length] = 0x80;
  const view = new DataView(data.buffer); view.setBigUint64(paddedLength - 8, bitLength, false);
  const h = new Uint32Array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
  const k = SHA256_K; const w = new Uint32Array(64);
  for (let offset = 0; offset < data.length; offset += 64) {
    for (let i = 0; i < 16; i += 1) w[i] = view.getUint32(offset + i * 4, false);
    for (let i = 16; i < 64; i += 1) {
      const a = w[i - 15], b = w[i - 2];
      const s0 = rotr(a, 7) ^ rotr(a, 18) ^ (a >>> 3); const s1 = rotr(b, 17) ^ rotr(b, 19) ^ (b >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let [a, b, c, d, e, f, g, q] = h;
    for (let i = 0; i < 64; i += 1) {
      const s1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25); const ch = (e & f) ^ (~e & g);
      const t1 = (q + s1 + ch + k[i] + w[i]) >>> 0; const s0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22); const maj = (a & b) ^ (a & c) ^ (b & c); const t2 = (s0 + maj) >>> 0;
      q = g; g = f; f = e; e = (d + t1) >>> 0; d = c; c = b; b = a; a = (t1 + t2) >>> 0;
    }
    h[0] = (h[0] + a) >>> 0; h[1] = (h[1] + b) >>> 0; h[2] = (h[2] + c) >>> 0; h[3] = (h[3] + d) >>> 0;
    h[4] = (h[4] + e) >>> 0; h[5] = (h[5] + f) >>> 0; h[6] = (h[6] + g) >>> 0; h[7] = (h[7] + q) >>> 0;
  }
  const output = Buffer.allocUnsafe(32); for (let i = 0; i < 8; i += 1) output.writeUInt32BE(h[i], i * 4); return output;
}
function rotr(value, count) { return (value >>> count) | (value << (32 - count)); }
const SHA256_K = new Uint32Array([0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]);
function hexDigest(bytes) { return sha256(bytes).toString('hex'); }

function canonicalModel(ir) {
  return record('V53.CompiledModel.2', [
    ir.languageVersion, ir.semanticsVersion, ir.numericProfile, ir.modelName, ir.modelInitial, ir.warningsAsErrors,
    canonicalLimits(ir.limits),
    sequence(ir.enums.map((item) => record('Enum', [item.name, sequence(item.members.slice().sort(utf8Compare))]))),
    sequence(ir.values.map((item) => record('Value', [item.name, item.storage, item.type, typed(item.initial.type, item.initial.value)]))),
    sequence(ir.events.map((item) => record('Event', [item.name, sequence(item.parameters.map((p) => record('Parameter', [p.name, p.type])))]))),
    sequence(ir.states.map(canonicalState)),
    sequence(ir.timers.map((item) => record('Timer', [item.name, item.owner]))),
    sequence(ir.transitions.map((item) => canonicalTransition(item.declaration))),
  ]);
}

function canonicalLimits(limits) {
  return record('Limits', ['modelBytes', 'states', 'transitions', 'values', 'hierarchyDepth', 'expressionDepth', 'expressionNodes', 'microsteps', 'evaluations', 'canonicalBytes'].map((key) => limits[key]));
}
function canonicalState(item) {
  const members = item.declaration.members;
  const entry = members.find((x) => x.kind === 'Lifecycle' && x.lifecycle === 'entry');
  const exit = members.find((x) => x.kind === 'Lifecycle' && x.lifecycle === 'exit');
  const invariant = members.find((x) => x.kind === 'Invariant');
  return record('State', [item.name, item.parent !== null, item.parent || '', item.initial !== null, item.initial || '', entry ? canonicalBlock(entry.body) : sequence([]), exit ? canonicalBlock(exit.body) : sequence([]), invariant ? canonicalExpression(invariant.expression) : sequence([])]);
}
function canonicalTransition(item) {
  return record('Transition', [
    item.name, canonicalSource(item.source), canonicalTrigger(item.trigger), item.transitionKind,
    item.target !== null, item.target ? item.target.join('.') : '', item.priority,
    item.guard !== null, item.guard ? canonicalExpression(item.guard) : sequence([]),
    item.action !== null, item.action ? canonicalBlock(item.action) : sequence([]),
  ]);
}
function canonicalSource(source) { return record('Source', [source.kind, source.path ? source.path.join('.') : '']); }
function canonicalTrigger(trigger) {
  if (trigger.kind === 'EventTrigger') return record('Trigger', [trigger.kind, trigger.event]);
  if (trigger.kind === 'TimeoutTrigger') return record('Trigger', [trigger.kind, trigger.timer.join('.')]);
  return record('Trigger', [trigger.kind, '']);
}
function canonicalBlock(block) { return sequence(block.statements.map(canonicalStatement)); }
function canonicalStatement(statement) {
  if (statement.kind === 'AssignmentStatement') return record('Assign', [statement.target, canonicalExpression(statement.expression)]);
  if (statement.kind === 'TimerStartStatement') return record('TimerStart', [statement.timer.join('.'), canonicalExpression(statement.duration)]);
  return record('TimerCancel', [statement.timer.join('.')]);
}
function canonicalExpression(expression) {
  switch (expression.kind) {
    case 'Literal': return record('Literal', [expression.literalType, typedLiteral(expression)]);
    case 'NameExpression': return record('Name', [expression.parts[0]]);
    case 'QualifiedNameExpression': return record('QualifiedName', [sequence(expression.parts)]);
    case 'UnaryExpression': return record('Unary', [expression.operator, canonicalExpression(expression.operand)]);
    case 'BinaryExpression': return record('Binary', [expression.operator, canonicalExpression(expression.left), canonicalExpression(expression.right)]);
    case 'CallExpression': return record('Call', [expression.callee, sequence(expression.args.map(canonicalExpression))]);
    default: throw new CanonicalError('CANONICAL_INVALID_VALUE', `未知の式${expression.kind}です。`);
  }
}
function typedLiteral(expression) {
  if (expression.literalType === 'bool') return typed('bool', expression.value === 'true');
  if (expression.literalType === 'string') return typed('string', expression.value);
  if (expression.literalType === 'int') return typed('int', Number(expression.value));
  if (expression.literalType === 'real') return typed('real', Number(expression.value));
  if (expression.literalType === 'duration') {
    const match = /^(\d+)(us|ms|s|min)$/.exec(expression.value); const scale = { us: 1, ms: 1000, s: 1000000, min: 60000000 };
    return typed('duration', Number(match[1]) * scale[match[2]]);
  }
  throw new CanonicalError('CANONICAL_INVALID_VALUE', '未知のリテラルです。');
}

function canonicalSemanticState(state) {
  return record('V53.SemanticState.1', [
    state.modelDigest, state.leafState,
    canonicalTypedEntries(state.inputs), canonicalTypedEntries(state.variables),
    typed('duration', state.logicalTime),
    sequence([...state.timers].sort(([a], [b]) => utf8Compare(a, b)).map(([name, timer]) => record('RuntimeTimer', [name, timer.running, typed('duration', timer.deadline)]))),
  ]);
}
function canonicalSnapshot(snapshot) {
  return record('V53.Snapshot.1', [snapshot.snapshotVersion, canonicalSemanticState(snapshot), snapshot.macrostepCount, canonicalStringSet(snapshot.stateCoverage), canonicalStringSet(snapshot.transitionCoverage), snapshot.historyCursor]);
}
function canonicalTypedEntries(entries) {
  return sequence([...entries].sort(([a], [b]) => utf8Compare(a, b)).map(([name, value]) => record('TypedEntry', [name, typed(value.type, value.value)])));
}
function canonicalStringSet(values) { return sequence([...values].sort(utf8Compare)); }
function utf8Compare(a, b) { return Buffer.from(a, 'utf8').compare(Buffer.from(b, 'utf8')); }

function modelDigest(ir, options) { return hexDigest(encode(canonicalModel(ir), options)); }
function semanticStateDigest(state, options) { return hexDigest(encode(canonicalSemanticState(state), options)); }
function snapshotDigest(snapshot, options) { return hexDigest(encode(canonicalSnapshot(snapshot), options)); }

module.exports = { TAG, MAX_BYTES, CanonicalError, record, sequence, typed, encode, strictUtf8, sha256, hexDigest, canonicalModel, canonicalSemanticState, canonicalSnapshot, modelDigest, semanticStateDigest, snapshotDigest };

},
"./compiler.cjs":function(module,exports,require){
'use strict';
const { VERSIONS } = require('./versions.cjs');

const fs = require('node:' + 'fs');
const path = require('node:' + 'path');
const { parse } = require('./parser.cjs');
const { DppDiagnosticError } = require('./diagnostic.cjs');
const { analyze } = require('./semantic.cjs');
const { LIMITS, checkResources } = require('./resources.cjs');
const { evaluateConstants, ConstantEvaluationError } = require('./constants.cjs');
const { modelDigest, canonicalModel, encode, hexDigest } = require('./canonical.cjs');
const { decodeSource } = require('./source.cjs');

function compileSource(source, options = {}) {
  const file = options.file || '<memory>';
  if (typeof source !== 'string') source = decodeSource(source, file);
  const documentRevision=options.documentRevision||hexDigest(Buffer.from(source,'utf8'));
  let ast;try{ast=tagFile(parse(source),file)}catch(error){if(!(error instanceof DppDiagnosticError))throw error;throw new DppDiagnosticError({...error.diagnostic,file,documentRevision})}
  return compileAst(ast, Buffer.byteLength(source, 'utf8'), {...options,documentRevision});
}

function compileAst(ast, sourceBytes, options = {}) {
  const limits = Object.freeze({ ...LIMITS, ...(options.limits || {}) });
  const analysis = analyze(ast);
  const resourceDiagnostics = checkResources(ast, sourceBytes, limits);
  const revision=options.documentRevision||'<uncompiled>';
  const diagnostics = [...analysis.diagnostics, ...resourceDiagnostics].map((item)=>({severity:'error',phase:'compile',documentRevision:revision,file:ast.file||'<memory>',startOffset:0,endOffset:0,...item}));
  // F-03: 単一ファイルコンパイルではimport文を明示拒否する
  if (ast.imports?.length > 0 && !options.packageCompile) {
    for (const imp of ast.imports) diagnostics.push({ code: 'NAME_IMPORT_UNSUPPORTED', severity: 'error', phase: 'compile', documentRevision: revision, message: 'import文は単一ファイルコンパイルでは使用できません。パッケージコンパイルを使用してください。', file: ast.file || '<memory>', startOffset: imp.span?.start || 0, endOffset: imp.span?.end || 0 });
  }
  const numericProfile = options.numericProfile || VERSIONS.numericProfile;
  const profileDiagnostic = (code, message, node = ast) => diagnostics.push({ code, message, severity: 'error', phase: 'compile', documentRevision: revision, file: node.file || ast.file || '<memory>', startOffset: node.span?.start || 0, endOffset: node.span?.end || 0 });
  if (![VERSIONS.numericProfile, 'finite-binary64-safe-int-basic-math'].includes(numericProfile)) profileDiagnostic('NUMERIC_PROFILE_UNSUPPORTED', '未対応の数値プロファイルです。');
  if (numericProfile === 'finite-binary64-safe-int-basic-math') {
    const visit = node => {
      if (!node || typeof node !== 'object') return;
      if (node.kind === 'CallExpression' && ['sqrt', 'pow', 'sin', 'cos', 'tan'].includes(node.callee)) profileDiagnostic('NUMERIC_PROFILE_FUNCTION', `基本数学プロファイルでは${node.callee}を使用できません。`, node);
      Object.values(node).forEach(visit);
    };
    visit(ast);
  }
  let constants = new Map();
  if (diagnostics.length === 0) {
    try { constants = evaluateConstants(analysis); }
    catch (error) {
      if (!(error instanceof ConstantEvaluationError)) throw error;
      diagnostics.push({ code: error.code, severity: 'error', phase: 'constant', documentRevision: revision, message: error.message, file: error.node?.file || '<memory>', startOffset: error.node?.span?.start || 0, endOffset: error.node?.span?.end || 0 });
    }
  }
  diagnostics.sort(compareDiagnostic);
  const ok = diagnostics.length === 0;
  const ir = ok ? buildIr(ast, analysis, constants, limits, options) : null;
  const canonicalBytes = ok ? encode(canonicalModel(ir)) : null;
  const digest = ok ? modelDigest(ir) : null;
  const documentRevisions = options.documentRevisions || Object.freeze({ [ast.file || '<memory>']: revision });
  return Object.freeze({ ok, ast, analysis, diagnostics: Object.freeze(diagnostics.map(Object.freeze)), constants, ir, modelDigest: digest, documentRevision: revision, documentRevisions, canonicalBytes, limits });
}

function compilePackage(entryFile, options = {}) {
  const rootDir = path.resolve(options.rootDir || path.dirname(path.resolve(entryFile)));
  const entry = path.resolve(entryFile);
  const readFile = options.readFile || ((name) => fs.readFileSync(name));
  const diagnostics = [];
  const completed = new Map(); const visiting = [];
  const revisions = new Map(), fileOrder = new Map();
  const finishFile = file => { const name = logicalPath(rootDir, file); if (!fileOrder.has(name)) fileOrder.set(name, fileOrder.size); };
  const finalize = items => items.map(item => {
    const file = path.isAbsolute(item.file) ? logicalPath(rootDir, item.file) : item.file;
    return Object.freeze({ ...item, file, documentRevision: revisions.get(file) || item.documentRevision || '<unavailable>' });
  }).sort((a, b) => comparePackageDiagnostic(a, b, fileOrder));
  const failed = () => failedPackage(finalize(diagnostics), freezeDocumentRevisions(revisions));

  const visit = (absoluteFile) => {
    const canonical = path.resolve(absoluteFile);
    if (completed.has(canonical)) return completed.get(canonical);
    const cycleIndex = visiting.indexOf(canonical);
    if (cycleIndex >= 0) {
      diagnostics.push(packageDiagnostic('NAME_IMPORT_CYCLE', `importが循環しています: ${[...visiting.slice(cycleIndex), canonical].map((item) => path.relative(rootDir, item)).join(' -> ')}`, canonical));
      return null;
    }
    let source;
    try {
      const input = readFile(canonical);
      if (input === undefined) throw new Error('not found');
      revisions.set(logicalPath(rootDir, canonical), hexDigest(typeof input === 'string' ? Buffer.from(input, 'utf8') : input));
      source = typeof input === 'string' ? input : decodeSource(input, logicalPath(rootDir, canonical));
    }
    catch (error) { diagnostics.push(error instanceof DppDiagnosticError ? error.diagnostic : packageDiagnostic('NAME_IMPORT_NOT_FOUND', `ファイルを読み込めません: ${path.relative(rootDir, canonical)}`, canonical)); finishFile(canonical); completed.set(canonical, null); return null; }
    let ast;
    try { ast = tagFile(parse(source), logicalPath(rootDir, canonical)); }
    catch (error) {
      if (!(error instanceof DppDiagnosticError)) throw error;
      diagnostics.push({ ...error.diagnostic, file: logicalPath(rootDir, canonical) }); finishFile(canonical); completed.set(canonical, null); return null;
    }
    visiting.push(canonical);
    const dependencies = [];
    for (const declaration of [...ast.imports].sort((a, b) => utf8Compare(a.path, b.path))) {
      const resolved = resolveImport(rootDir, canonical, declaration.path, declaration, diagnostics);
      if (resolved) { const dependency = visit(resolved); if (dependency) dependencies.push(dependency); }
    }
    visiting.pop();
    finishFile(canonical);
    const record = { ast, source, absoluteFile: canonical, dependencies };
    completed.set(canonical, record); return record;
  };

  if (!isWithin(rootDir, entry)) diagnostics.push(packageDiagnostic('NAME_IMPORT_OUTSIDE_ROOT', 'エントリーファイルがパッケージルート外です。', entry));
  const root = diagnostics.length ? null : visit(entry);
  if (!root || diagnostics.length) return failed();

  const ordered = []; const seen = new Set();
  const flatten = (record) => { if (seen.has(record.absoluteFile)) return; seen.add(record.absoluteFile); for (const dep of record.dependencies) flatten(dep); ordered.push(record); };
  flatten(root);
  for (const record of ordered) if (record.ast.model.name !== root.ast.model.name) diagnostics.push(packageDiagnostic('NAME_IMPORT_MODEL_MISMATCH', `model ${record.ast.model.name} はエントリの ${root.ast.model.name} と一致しません。`, record.absoluteFile));
  if (diagnostics.length) return failed();

  const declarations = ordered.flatMap((record) => record.ast.model.declarations);
  const merged = Object.freeze({
    kind: 'Document', language: 'dpp', version: '1.0', imports: Object.freeze([]), file: logicalPath(rootDir, entry),
    model: Object.freeze({ ...root.ast.model, declarations: Object.freeze(declarations), file: logicalPath(rootDir, entry) }),
    span: root.ast.span,
  });
  const bytes = ordered.reduce((sum, record) => sum + Buffer.byteLength(record.source, 'utf8'), 0);
  const documentRevisions = freezeDocumentRevisions(revisions);
  const documentRevision = documentRevisions[logicalPath(rootDir, entry)] || '<unavailable>';
  const result = compileAst(merged, bytes, { ...options, packageCompile: true, documentRevision, documentRevisions });
  const files = ordered.map((record) => logicalPath(rootDir, record.absoluteFile));
  const packageDiagnostics = finalize(result.diagnostics);
  return Object.freeze({ ...result, diagnostics: Object.freeze(packageDiagnostics), documentRevision, documentRevisions, files: Object.freeze(files), rootDir });
}

function resolveImport(rootDir, fromFile, requested, node, diagnostics) {
  if (requested.includes('\\') || path.isAbsolute(requested) || /^[A-Za-z]:/.test(requested) || /^[a-z]+:/i.test(requested) || !requested.endsWith('.dpp')) {
    diagnostics.push({ ...packageDiagnostic('NAME_IMPORT_PATH', `無効なimportパスです: ${requested}`, fromFile), startOffset: node.span.start, endOffset: node.span.end }); return null;
  }
  const resolved = path.resolve(path.dirname(fromFile), ...requested.split('/'));
  if (!isWithin(rootDir, resolved)) { diagnostics.push({ ...packageDiagnostic('NAME_IMPORT_OUTSIDE_ROOT', `importがパッケージルート外を参照します: ${requested}`, fromFile), startOffset: node.span.start, endOffset: node.span.end }); return null; }
  if (fs.existsSync(resolved) && !hasExactCase(rootDir, resolved)) { diagnostics.push({ ...packageDiagnostic('NAME_IMPORT_CASE_AMBIGUOUS', `importパスの大文字小文字が実ファイルと一致しません: ${requested}`, fromFile), startOffset: node.span.start, endOffset: node.span.end }); return null; }
  return resolved;
}

function hasExactCase(rootDir, target) {
  const parts = path.relative(rootDir, target).split(path.sep).filter(Boolean); let cursor = rootDir;
  for (const part of parts) {
    let entries; try { entries = fs.readdirSync(cursor); } catch { return true; }
    if (!entries.includes(part)) return false;
    cursor = path.join(cursor, part);
  }
  return true;
}
function isWithin(rootDir, target) { const relative = path.relative(rootDir, target); return relative === '' || (!relative.startsWith(`..${path.sep}`) && relative !== '..' && !path.isAbsolute(relative)); }
function logicalPath(rootDir, file) { return path.relative(rootDir, file).split(path.sep).join('/') || path.basename(file); }
function packageDiagnostic(code, message, file) { return { code, severity: 'error', phase: 'import', message, file: String(file), startOffset: 0, endOffset: 0 }; }
function failedPackage(diagnostics, documentRevisions = Object.freeze({})) { return Object.freeze({ ok: false, diagnostics: Object.freeze(diagnostics.map(Object.freeze)), ast: null, analysis: null, constants: new Map(), ir: null, documentRevision: '<unavailable>', documentRevisions, files: Object.freeze([]) }); }
function compareDiagnostic(a, b) { return String(a.file).localeCompare(String(b.file), 'en') || a.startOffset - b.startOffset || a.endOffset - b.endOffset || a.code.localeCompare(b.code, 'en'); }
function comparePackageDiagnostic(a, b, fileOrder) {
  const ai = fileOrder.has(a.file) ? fileOrder.get(a.file) : Number.MAX_SAFE_INTEGER;
  const bi = fileOrder.has(b.file) ? fileOrder.get(b.file) : Number.MAX_SAFE_INTEGER;
  return ai - bi || a.startOffset - b.startOffset || a.endOffset - b.endOffset || a.code.localeCompare(b.code, 'en');
}
function utf8Compare(a, b) { return Buffer.from(String(a), 'utf8').compare(Buffer.from(String(b), 'utf8')); }
function freezeDocumentRevisions(revisions) {
  return Object.freeze(Object.fromEntries([...revisions.entries()].sort(([a], [b]) => utf8Compare(a, b))));
}

function tagFile(value, file) {
  if (Array.isArray(value)) return Object.freeze(value.map((item) => tagFile(item, file)));
  if (!value || typeof value !== 'object') return value;
  const clone = {};
  for (const [key, item] of Object.entries(value)) clone[key] = tagFile(item, file);
  if (typeof value.kind === 'string') clone.file = file;
  return Object.freeze(clone);
}

function buildIr(ast, analysis, constants, limits, options = {}) {
  const modelInitial = ast.model.declarations.find((item) => item.kind === 'InitialDeclaration')?.target || null;
  const enums = [...analysis.symbols.types.values()].filter((item) => item.kind === 'enum').map((item) => ({ name: item.name, members: [...(item.node.members || [])] })).sort(byName);
  const values = [...analysis.symbols.values.values()].map((item) => ({ name: item.name, storage: item.storage, type: item.valueType, initial: constants.get(item.name) })).sort(byName);
  const events = [...analysis.symbols.events.values()].map((item) => ({ name: item.name, parameters: [...item.parameters.values()].map((parameter) => ({ name: parameter.name, type: parameter.valueType })) })).sort(byName);
  const states = [...analysis.symbols.states.values()].map((item) => ({ name: item.path, parent: item.parent?.path || null, initial: item.initials[0]?.target || null, declaration: item.declaration })).sort(byName);
  const timers = [...analysis.symbols.timers.values()].map((item) => ({ name: item.path, owner: item.owner.path })).sort(byName);
  const transitions = [...analysis.symbols.transitions.values()].map((item) => ({ name: item.name, declaration: item.declaration })).sort(byName);
  return deepFreeze({ kind: 'V53TypedIR', languageVersion: VERSIONS.language, semanticsVersion: VERSIONS.semantics, numericProfile: options.numericProfile || VERSIONS.numericProfile, warningsAsErrors: Boolean(options.warningsAsErrors), modelName: ast.model.name, modelInitial, limits: { ...limits }, enums, values, events, states, timers, transitions });
}
function byName(a, b) { return Buffer.from(a.name, 'utf8').compare(Buffer.from(b.name, 'utf8')); }
function deepFreeze(value) { if (!value || typeof value !== 'object' || Object.isFrozen(value)) return value; for (const child of Object.values(value)) deepFreeze(child); return Object.freeze(value); }

module.exports = { compileSource, compilePackage, compileAst, tagFile, buildIr, resolveImport };

},
"./constants.cjs":function(module,exports,require){
'use strict';

const MAX_INT = 9007199254740991n;
const UNIT = Object.freeze({ us: 1n, ms: 1000n, s: 1000000n, min: 60000000n });

class ConstantEvaluationError extends Error {
  constructor(code, message, node) { super(message); this.code = code; this.node = node; }
}

function evaluateConstants(analysis) {
  const cache = new Map(); const active = new Set();
  const values = analysis.symbols.values;
  const evaluateNamed = (name) => {
    if (cache.has(name)) return cache.get(name);
    const symbol = values.get(name);
    if (!symbol) throw new ConstantEvaluationError('NAME_UNDEFINED', `${name}は宣言されていません。`, analysis.model);
    if (active.has(name)) throw new ConstantEvaluationError('NAME_CONST_CYCLE', `const ${name}の依存が循環しています。`, symbol.node);
    active.add(name);
    const value = evaluateExpression(symbol.node.initializer, evaluateNamed);
    active.delete(name); cache.set(name, value); return value;
  };
  for (const [name] of values) evaluateNamed(name);
  return cache;
}

function evaluateExpression(node, resolveName = () => { throw new Error('name unavailable'); }, execution = null) {
  execution?.consume?.(node);
  switch (node.kind) {
    case 'Literal': return literal(node);
    case 'NameExpression': return node.parts[0] === 'PI' ? typed('real', Math.PI) : resolveName(node.parts[0]);
    case 'QualifiedNameExpression': return typed(node.parts[0], node.parts[1]);
    case 'UnaryExpression': return unary(node.operator, evaluateExpression(node.operand, resolveName, execution), node);
    case 'BinaryExpression': return binary(node, resolveName, execution);
    case 'CallExpression': return call(node, resolveName, execution);
    default: throw new ConstantEvaluationError('CANONICAL_INVALID_VALUE', `評価できない式${node.kind}です。`, node);
  }
}

function typed(type, value) { return Object.freeze({ type, value }); }
function literal(node) {
  if (node.literalType === 'bool') return typed('bool', node.value === 'true');
  if (node.literalType === 'string') return typed('string', node.value);
  if (node.literalType === 'int') return intResult(BigInt(node.value), node);
  if (node.literalType === 'real') return realResult(Number(node.value), node);
  if (node.literalType === 'duration') {
    const match = /^(\d+)(us|ms|s|min)$/.exec(node.value);
    return durationResult(BigInt(match[1]) * UNIT[match[2]], node);
  }
  throw new ConstantEvaluationError('CANONICAL_INVALID_VALUE', `不明なリテラル型${node.literalType}です。`, node);
}
function intResult(value, node) {
  if (value < -MAX_INT || value > MAX_INT) throw new ConstantEvaluationError('EVAL_OVERFLOW', 'int演算が範囲外です。', node);
  return typed('int', Number(value));
}
function durationResult(value, node) {
  if (value < 0n) throw new ConstantEvaluationError('EVAL_NEGATIVE_DURATION', 'durationが負になりました。', node);
  if (value > MAX_INT) throw new ConstantEvaluationError('EVAL_OVERFLOW', 'durationが範囲外です。', node);
  return typed('duration', Number(value));
}
function realResult(value, node) {
  if (!Number.isFinite(value)) throw new ConstantEvaluationError('EVAL_NON_FINITE', 'real演算結果が有限値ではありません。', node);
  return typed('real', Object.is(value, -0) ? 0 : value);
}

function unary(operator, operand, node) {
  if (operator === 'NOT') return typed('bool', !operand.value);
  if (operator === '+') return operand;
  if (operand.type === 'int') return intResult(-BigInt(operand.value), node);
  return realResult(-operand.value, node);
}

function binary(node, resolveName, execution) {
  const left = evaluateExpression(node.left, resolveName, execution);
  if (node.operator === 'AND' && !left.value) return typed('bool', false);
  if (node.operator === 'OR' && left.value) return typed('bool', true);
  const right = evaluateExpression(node.right, resolveName, execution);
  const op = node.operator;
  if (op === 'AND') return typed('bool', left.value && right.value);
  if (op === 'OR') return typed('bool', left.value || right.value);
  if (op === 'XOR') return typed('bool', Boolean(left.value) !== Boolean(right.value));
  if (op === '==') return typed('bool', Object.is(left.value, right.value) || left.value === right.value);
  if (op === '!=') return typed('bool', !(Object.is(left.value, right.value) || left.value === right.value));
  if (['<', '<=', '>', '>='].includes(op)) return typed('bool', ({ '<': left.value < right.value, '<=': left.value <= right.value, '>': left.value > right.value, '>=': left.value >= right.value })[op]);
  if (left.type === 'int') {
    const a = BigInt(left.value); const b = BigInt(right.value);
    if (op === '+') return intResult(a + b, node);
    if (op === '-') return intResult(a - b, node);
    if (op === '*') return intResult(a * b, node);
    if (op === '%') { if (b === 0n) throw new ConstantEvaluationError('EVAL_DIV_ZERO', '剰余の除数が0です。', node); return intResult(a % b, node); }
  }
  if (left.type === 'duration') {
    const a = BigInt(left.value); const b = BigInt(right.value);
    if (op === '+') return durationResult(a + b, node);
    if (op === '-') return durationResult(a - b, node);
  }
  if (left.type === 'real') {
    if (op === '/' && right.value === 0) throw new ConstantEvaluationError('EVAL_DIV_ZERO', '除数が0です。', node);
    return realResult(({ '+': left.value + right.value, '-': left.value - right.value, '*': left.value * right.value, '/': left.value / right.value })[op], node);
  }
  throw new ConstantEvaluationError('TYPE_OPERATOR_UNSUPPORTED', `演算子${op}を評価できません。`, node);
}

function call(node, resolveName, execution) {
  const args = node.args.map((arg) => evaluateExpression(arg, resolveName, execution));
  const value = args.map((arg) => arg.value);
  switch (node.callee) {
    case 'to_real': return realResult(value[0], node);
    case 'abs': return args[0].type === 'int' ? intResult(value[0] < 0 ? -BigInt(value[0]) : BigInt(value[0]), node) : realResult(Math.abs(value[0]), node);
    case 'min': case 'max': {
      const result = node.callee === 'min' ? Math.min(...value) : Math.max(...value);
      return args[0].type === 'int' ? intResult(BigInt(result), node) : realResult(result, node);
    }
    case 'floor': return intResult(BigInt(Math.floor(value[0])), node);
    case 'ceil': return intResult(BigInt(Math.ceil(value[0])), node);
    case 'round': {
      const x = value[0], t = Math.trunc(x);
      const rounded = Math.abs(x - t) >= 0.5 ? t + Math.sign(x) : t;
      return intResult(BigInt(rounded), node);
    }
    case 'sqrt': if (value[0] < 0) throw new ConstantEvaluationError('EVAL_DOMAIN', 'sqrtの引数が負です。', node); return realResult(Math.sqrt(value[0]), node);
    case 'pow':
      if (value[0] === 0 && value[1] < 0) throw new ConstantEvaluationError('EVAL_DOMAIN', '0の負べきは未定義です。', node);
      if (value[0] < 0 && !Number.isInteger(value[1])) throw new ConstantEvaluationError('EVAL_DOMAIN', '負の底の非整数べきは未定義です。', node);
      return realResult(Math.pow(value[0], value[1]), node);
    case 'sin': return realResult(Math.sin(value[0]), node);
    case 'cos': return realResult(Math.cos(value[0]), node);
    case 'tan': return realResult(Math.tan(value[0]), node);
    default: throw new ConstantEvaluationError('CALL_UNKNOWN', `関数${node.callee}は未対応です。`, node);
  }
}

module.exports = { evaluateConstants, evaluateExpression, ConstantEvaluationError };
},
"./cp1-conformance.cjs":function(module,exports,require){
'use strict';

const { encode, typed, sequence, record, hexDigest } = require('./canonical.cjs');

function decodeVectorInput(input) {
  if (!input || typeof input.kind !== 'string') throw new TypeError('CP1 vector input is invalid');
  if (input.kind === 'raw') return input.value;
  if (input.kind === 'typed') return typed(input.type, input.value === '-0' ? -0 : input.value);
  if (input.kind === 'sequence') return sequence(input.values);
  if (input.kind === 'record') return record(input.schema, input.fields);
  throw new TypeError(`unknown CP1 vector kind: ${input.kind}`);
}

function runCp1Vectors(document) {
  if (!document || document.format !== 'V53-CP1-TestVectors-1' || !Array.isArray(document.vectors)) {
    return Object.freeze({ ok: false, total: 0, passed: 0, failures: Object.freeze([{ id: '<document>', reason: 'VECTOR_FORMAT' }]) });
  }
  const failures = [];
  const ids = new Set();
  for (const vector of document.vectors) {
    try {
      if (!vector?.id || ids.has(vector.id)) throw new Error('VECTOR_ID');
      ids.add(vector.id);
      const bytes = encode(decodeVectorInput(vector.input));
      const hex = bytes.toString('hex');
      if (hex !== vector.hex) failures.push(Object.freeze({ id: vector.id, reason: 'BYTE_MISMATCH', expected: vector.hex, actual: hex }));
      else {
        const digest = hexDigest(bytes);
        if (digest !== vector.sha256) failures.push(Object.freeze({ id: vector.id, reason: 'DIGEST_MISMATCH', expected: vector.sha256, actual: digest }));
      }
    } catch (error) { failures.push(Object.freeze({ id: vector?.id || '<missing>', reason: error.message || error.name })); }
  }
  return Object.freeze({ ok: failures.length === 0, total: document.vectors.length, passed: document.vectors.length - failures.length, failures: Object.freeze(failures) });
}

module.exports = { decodeVectorInput, runCp1Vectors };

},
"./diagnostic.cjs":function(module,exports,require){
'use strict';
class DppDiagnosticError extends Error {
  constructor(diagnostic) {
    super(diagnostic.message);
    this.name = 'DppDiagnosticError';
    this.diagnostic = Object.freeze({ severity: 'error', documentRevision: '<uncompiled>', file: '<memory>', startOffset: 0, endOffset: 0, ...diagnostic });
  }
}

function fail(code, phase, message, startOffset, endOffset = startOffset + 1) {
  throw new DppDiagnosticError({ code, phase, message, startOffset, endOffset });
}

module.exports = { DppDiagnosticError, fail };

},
"./diagram.cjs":function(module,exports,require){
'use strict';

function buildDiagramLayout(ir, options = {}) {
  const direction = options.direction === 'TB' ? 'TB' : 'LR'; const query = String(options.query || '').trim().toLowerCase();
  const maxNodes = positiveLimit(options.maxNodes); const maxLinks = positiveLimit(options.maxLinks);
  const stateMap = new Map(ir.states.map((state) => [state.name, state])); const children = new Map();
  for (const name of stateMap.keys()) { const parent = parentName(name); if (!children.has(parent)) children.set(parent, []); children.get(parent).push(name); }
  for (const values of children.values()) values.sort(utf8Compare);
  // Reserve room beside loops before positioning sibling states and wildcard nodes.
  const loopSpace = new Map(), loopCounts = new Map();
  for (const { declaration: t } of ir.transitions) {
    const source = sourceName(t.source);
    if (t.transitionKind !== 'internal' && source !== t.target.join('.')) continue;
    const index = loopCounts.get(source) || 0;
    loopCounts.set(source, index + 1);
    const margin = 65 + index * 24 + 28 + (t.name.length + triggerName(t.trigger).length + 3) * 11;
    loopSpace.set(source, Math.max(loopSpace.get(source) || 0, margin));
  }
  const wildcardGutter = Math.max(0, ...[...loopSpace].filter(([name]) => name.includes('*')).map(([, margin]) => 150 + margin));
  const sizes = new Map(); for (const root of children.get('') || []) measure(root, children, sizes, direction, loopSpace);
  const nodes = []; let cursor = direction === 'LR' ? 100 : Math.max(100, wildcardGutter);
  for (const root of children.get('') || []) { const size = sizes.get(root); layout(root, direction === 'LR' ? Math.max(180, wildcardGutter) : cursor, direction === 'LR' ? cursor : 100, children, sizes, direction, nodes, query, loopSpace); cursor += (direction === 'LR' ? size.height : size.width + (loopSpace.get(root) || 0)) + 70; }
  const preferredStateIds = new Set(options.selectedState ? [options.selectedState] : []);
  for (const item of ir.transitions) {
    const transition=item.declaration, source=sourceName(transition.source), target=transition.transitionKind==='internal'?source.replace(/\.\*$/,''):transition.target.join('.');
    if (transition.name===options.selectedTransition || matches(query,transition.name,source,target,triggerName(transition.trigger))) { if (!source.includes('*')) preferredStateIds.add(source); preferredStateIds.add(target); }
  }
  const visibleNodes = limitPreferred(nodes, maxNodes, (node) => node.match || preferredStateIds.has(node.id));
  const positions = new Map(visibleNodes.map((node) => [node.id, node])); const wildcardSources = [...new Set(ir.transitions.map((item) => sourceName(item.declaration.source)).filter((name) => name.includes('*')))];
  const wildcardNodes = wildcardSources.sort(utf8Compare).map((source, index) => ({ id: `wildcard:${source}`, source, x: 25, y: 110 + index * 90, width: 125, height: 54, match: matches(query, source) }));
  const allLinks = ir.transitions.map((item, index) => {
    const transition = item.declaration; const source = sourceName(transition.source); const target = transition.transitionKind === 'internal' ? source.replace(/\.\*$/, '') : transition.target.join('.');
    const from = source.includes('*') ? wildcardNodes.find((node) => node.source === source) : positions.get(source);
    const to = transition.transitionKind === 'internal' ? from : positions.get(target);
    return { id: transition.name, source, target, trigger: triggerName(transition.trigger), priority: transition.priority, internal: transition.transitionKind === 'internal', self: source === target, from, to, lane: index % 5, match: matches(query, transition.name, source, target, triggerName(transition.trigger)) };
  }).filter((link) => link.from && link.to);
  const links = limitPreferred(allLinks, maxLinks, (link) => link.match || link.id === options.selectedTransition);
  const loopGroups = new Map();
  for (const link of links) if (link.internal || link.self) {
    if (!loopGroups.has(link.from.id)) loopGroups.set(link.from.id, []);
    loopGroups.get(link.from.id).push(link);
  }
  for (const group of loopGroups.values()) group.forEach((link, index) => {
    const node = link.from, x = node.x + node.width;
    const y = node.y + node.height * (index + 1) / (group.length + 1);
    const dy = Math.min(12, node.height / (group.length + 1) / 3), reach = 65 + index * 24;
    const labelX = x + reach * .75 + 8;
    link.loop = { d: `M${x} ${y - dy} C ${x + reach} ${y - dy - 25} ${x + reach} ${y + dy + 25} ${x} ${y + dy}`,
      labelX, labelY: y + 4, labelRight: labelX + (link.id.length + link.trigger.length + 3) * 11 };
  });
  const maxX = Math.max(900, ...visibleNodes.map((node) => node.x + node.width), ...wildcardNodes.map((node) => node.x + node.width), ...links.map(link => link.loop?.labelRight || 0)) + 60;
  const maxY = Math.max(500, ...visibleNodes.map((node) => node.y + node.height), ...wildcardNodes.map((node) => node.y + node.height)) + 60;
  return Object.freeze({ direction, query, width: maxX, height: maxY, nodes: Object.freeze(visibleNodes), wildcardNodes: Object.freeze(wildcardNodes), links: Object.freeze(links), totalNodes: nodes.length, totalLinks: ir.transitions.length, omittedNodes: nodes.length-visibleNodes.length, omittedLinks: ir.transitions.length-links.length, matchingStates: nodes.filter((node) => node.match).length, matchingTransitions: allLinks.filter((link) => link.match).length });
}

function positiveLimit(value) { return Number.isSafeInteger(value) && value >= 0 ? value : Number.POSITIVE_INFINITY; }
function limitPreferred(values, limit, preferred) {
  if (values.length <= limit) return values;
  const result = [], used = new Set();
  for (let i=0;i<values.length&&result.length<limit;i++) if (preferred(values[i])) { result.push(values[i]); used.add(i); }
  for (let i=0;i<values.length&&result.length<limit;i++) if (!used.has(i)) result.push(values[i]);
  return result;
}

function measure(name, children, sizes, direction, loopSpace) {
  const direct = children.get(name) || [];
  if (!direct.length) { const size = { width: 170, height: 72 }; sizes.set(name, size); return size; }
  const childSizes = direct.map((child) => measure(child, children, sizes, direction, loopSpace));
  const childWidths = childSizes.map((size, index) => size.width + (loopSpace.get(direct[index]) || 0));
  const size = direction === 'LR'
    ? { width: Math.max(230, childWidths.reduce((sum, width) => sum + width, 0) + Math.max(0, direct.length - 1) * 24 + 40), height: Math.max(...childSizes.map((item) => item.height)) + 88 }
    : { width: Math.max(...childWidths) + 50, height: childSizes.reduce((sum, item) => sum + item.height, 0) + Math.max(0, direct.length - 1) * 24 + 70 };
  sizes.set(name, size); return size;
}

function layout(name, x, y, children, sizes, direction, nodes, query, loopSpace, depth = 0) {
  const size = sizes.get(name); const direct = children.get(name) || []; const node = { id: name, x, y, width: size.width, height: size.height, depth, parent: parentName(name), isParent: direct.length > 0, match: matches(query, name) }; nodes.push(node);
  let cursor = direction === 'LR' ? x + 20 : y + 48;
  for (const child of direct) {
    const childSize = sizes.get(child); const cx = direction === 'LR' ? cursor : x + 25; const cy = direction === 'LR' ? y + 48 : cursor;
    layout(child, cx, cy, children, sizes, direction, nodes, query, loopSpace, depth + 1); cursor += (direction === 'LR' ? childSize.width + (loopSpace.get(child) || 0) : childSize.height) + 24;
  }
}

function parentName(name) { const index = name.lastIndexOf('.'); return index < 0 ? '' : name.slice(0, index); }
function sourceName(source) { if (source.kind === 'GlobalWildcardSource') return '*'; const base = source.path.join('.'); return source.kind === 'DescendantWildcardSource' ? `${base}.*` : base; }
function triggerName(trigger) { if (trigger.kind === 'AutoTrigger') return 'auto'; if (trigger.kind === 'EventTrigger') return trigger.event; return `timeout(${trigger.timer.join('.')})`; }
function matches(query, ...values) { return Boolean(query) && values.some((value) => String(value).toLowerCase().includes(query)); }
function utf8Compare(a, b) { return Buffer.from(a, 'utf8').compare(Buffer.from(b, 'utf8')); }

module.exports = { buildDiagramLayout, parentName, sourceName, triggerName };

},
"./engine.cjs":function(module,exports,require){
'use strict';

const { RuntimeError, evaluate, executeBlock } = require('./runtime.cjs');
const { semanticStateDigest, snapshotDigest } = require('./canonical.cjs');
const { Journal, canonicalOperation } = require('./journal.cjs');
const { exportSession: encodeSession, importSession: decodeSession, snapshotToDto } = require('./session.cjs');
const { VERSIONS } = require('./versions.cjs');

const PRIORITY = Object.freeze({ interrupt: 3, high: 2, normal: 1, low: 0 });

class V53Engine {
  constructor(compilation, options = {}) {
    if (!compilation?.ok || !compilation.ir) throw new TypeError('successful V53 compilation is required');
    this.compilation = compilation;
    this.ir = compilation.ir;
    this.modelDigest = compilation.modelDigest;
    this.documentRevision = compilation.documentRevision || compilation.modelDigest;
    this.documentRevisions = compilation.documentRevisions || Object.freeze({});
    this.semanticDigest = options.semanticDigest || semanticStateDigest;
    this.control = 'NotStarted';
    this.committed = null;
    this.history = [];
    this.historyCursor = -1;
    this.lastDiagnostic = null;
    this.states = new Map(this.ir.states.map((state) => [state.name, state]));
    this.events = new Map(this.ir.events.map((event) => [event.name, event]));
    this.transitions = this.ir.transitions.map((item) => item.declaration);
    this.enums = new Map(this.ir.enums.map((item) => [item.name, new Set(item.members)]));
    this.valueDefs = new Map(this.ir.values.map((item) => [item.name, item]));
    this.journal = new Journal({
      formatVersion: VERSIONS.journal, languageVersion: this.ir.languageVersion,
      semanticsVersion: this.ir.semanticsVersion, numericProfile: this.ir.numericProfile,
      limits: this.ir.limits, modelDigest: this.modelDigest,
    });
  }

  start(inputPatch = {}) {
    const operation = { kind: 'start', inputs: inputPatch }; const before = this.committedDigest();
    try { canonicalOperation(operation); } catch { return this.rejection('JOURNAL_VALUE'); }
    if (this.control === 'Busy') return this.recordOperation(operation, before, this.rejection('ENGINE_BUSY'));
    const previousControl = this.control;
    this.control = 'Busy';
    const work = this.newRuntime(); const trace = []; const counter = this.newCounter();
    try {
      this.applyInputs(work, inputPatch);
      const path = this.initialPath();
      for (const stateName of path) { this.enterState(work, stateName, new Map(), trace, counter); }
      work.leafState = path.at(-1);
      this.processAuto(work, trace, counter);
      this.checkInvariants(work, counter);
      work.macrostepCount = 0;
      const snapshot = this.freezeSnapshot(work, 0);
      this.committed = snapshot; this.history = [snapshot]; this.historyCursor = 0;
      this.control = 'Idle'; this.lastDiagnostic = null;
      return this.recordOperation(operation, before, this.success('OK', snapshot, trace));
    } catch (error) {
      if (error instanceof RuntimeRejection) {
        this.control = previousControl;
        return this.recordOperation(operation, before, this.rejection(error.code));
      }
      return this.recordOperation(operation, before, this.failure(error, trace));
    }
  }

  query(eventName, args = {}, inputPatch = undefined) {
    if (this.control !== 'Idle') return this.rejection(this.control === 'Busy' ? 'ENGINE_BUSY' : this.control === 'Error_Lock' ? 'ENGINE_ERROR_LOCK' : 'ENGINE_NOT_STARTED');
    const work = cloneRuntime(this.committed); const trace = [];
    try {
      if (inputPatch) this.applyInputs(work, inputPatch);
      if (!this.events.has(eventName)) return this.rejection('EVENT_UNKNOWN');
      const parameters = this.validateEvent(eventName, args);
      const resolution = this.resolve(work, { kind: 'event', name: eventName }, parameters, this.newCounter());
      if (!resolution.transition) return this.rejection(resolution.code);
      return Object.freeze({ ok: true, code: 'OK', transitionId: resolution.transition.name, candidates: resolution.candidates.map((item) => item.transition.name), state: this.committed.leafState, trace: Object.freeze(trace) });
    } catch (error) { return error instanceof RuntimeRejection ? this.rejection(error.code) : this.operationError(error, trace, false); }
  }

  dispatch(eventName, args = {}, inputPatch = undefined) {
    return this.mutate((work, trace, counter) => {
      if (inputPatch) this.applyInputs(work, inputPatch);
      if (!this.events.has(eventName)) return { rejection: 'EVENT_UNKNOWN' };
      const parameters = this.validateEvent(eventName, args);
      const resolution = this.resolve(work, { kind: 'event', name: eventName }, parameters, counter);
      if (!resolution.transition) return { rejection: resolution.code };
      this.executeTransition(work, resolution.transition, parameters, trace, counter);
      this.processAuto(work, trace, counter);
      this.checkInvariants(work, counter);
      return null;
    }, { kind: 'dispatch', event: eventName, arguments: args, inputs: inputPatch });
  }

  setInputs(patch) {
    return this.mutate((work, trace, counter) => {
      this.applyInputs(work, patch);
      this.processAuto(work, trace, counter);
      this.checkInvariants(work, counter);
      return null;
    }, { kind: 'setInputs', inputs: patch });
  }

  advance(duration) {
    return this.mutate((work, trace, counter) => {
      const amount = this.coerceValue('duration', duration, 'advance', 'advance');
      const target = work.logicalTime + amount.value;
      if (!Number.isSafeInteger(target)) throw new RuntimeError('EVAL_OVERFLOW', '論理時刻が範囲外です。');
      while (true) {
        const due = [...work.timers.entries()].filter(([, timer]) => timer.running && timer.deadline <= target)
          .sort((a, b) => a[1].deadline - b[1].deadline || utf8Compare(a[0], b[0]))[0];
        if (!due) break;
        work.logicalTime = due[1].deadline;
        work.timers.set(due[0], { running: false, deadline: 0 });
        const resolution = this.resolve(work, { kind: 'timeout', timer: due[0] }, new Map(), counter);
        if (!resolution.transition) throw new RuntimeError('EVENT_UNHANDLED', `タイマー${due[0]}のtimeoutを処理する遷移がありません。`);
        this.executeTransition(work, resolution.transition, new Map(), trace, counter);
        this.processAuto(work, trace, counter);
      }
      work.logicalTime = target;
      this.processAuto(work, trace, counter);
      this.checkInvariants(work, counter);
      return null;
    }, { kind: 'advance', duration });
  }

  mutate(operation, journalOperation) {
    try { canonicalOperation(journalOperation); } catch { return this.rejection('JOURNAL_VALUE'); }
    const before = this.committedDigest();
    if (this.control !== 'Idle') return this.recordOperation(journalOperation, before, this.rejection(this.control === 'Busy' ? 'ENGINE_BUSY' : this.control === 'Error_Lock' ? 'ENGINE_ERROR_LOCK' : 'ENGINE_NOT_STARTED'));
    this.control = 'Busy'; const work = cloneRuntime(this.committed); const trace = []; const counter = this.newCounter();
    try {
      const outcome = operation(work, trace, counter);
      if (outcome?.rejection) { this.control = 'Idle'; return this.recordOperation(journalOperation, before, this.rejection(outcome.rejection)); }
      work.macrostepCount += 1;
      const snapshot = this.freezeSnapshot(work, this.historyCursor + 1);
      this.history.splice(this.historyCursor + 1); this.history.push(snapshot); this.historyCursor += 1;
      this.committed = snapshot; this.control = 'Idle'; this.lastDiagnostic = null;
      return this.recordOperation(journalOperation, before, this.success('OK', snapshot, trace));
    } catch (error) {
      if (error instanceof RuntimeRejection) { this.control = 'Idle'; return this.recordOperation(journalOperation, before, this.rejection(error.code)); }
      return this.recordOperation(journalOperation, before, this.failure(error, trace));
    }
  }

  processAuto(work, trace, counter) {
    const seen = new Map();
    while (true) {
      const key = this.semanticDigest(this.stateForDigest(work));
      const bucket = seen.get(key) || [];
      if (!bucket.some((candidate) => runtimeEqual(work, candidate))) bucket.push(cloneRuntime(work));
      seen.set(key, bucket);
      const resolution = this.resolve(work, { kind: 'auto' }, new Map(), counter);
      if (!resolution.transition) return;
      this.executeTransition(work, resolution.transition, new Map(), trace, counter);
      const afterKey = this.semanticDigest(this.stateForDigest(work));
      if ((seen.get(afterKey) || []).some((candidate) => runtimeEqual(work, candidate))) throw new RuntimeError('NON_PROGRESS_LOOP', 'auto遷移が既出の意味状態へ戻りました。');
    }
  }

  resolve(work, trigger, parameters, counter = this.newCounter()) {
    if (trigger.kind === 'event' && !this.events.has(trigger.name)) return { transition: null, code: 'EVENT_UNKNOWN', candidates: [] };
    const sourceMatches = this.transitions.filter((transition) => this.triggerMatches(transition.trigger, trigger) && this.sourceMatches(transition.source, work.leafState));
    if (sourceMatches.length === 0) return { transition: null, code: trigger.kind === 'auto' ? 'STABLE' : 'EVENT_UNHANDLED', candidates: [] };
    const evaluated = []; const errors = [];
    for (const transition of sourceMatches) {
      try {
        const enabled = transition.guard ? evaluate(transition.guard, work, parameters, counter).value : true;
        evaluated.push({ transition, enabled });
      } catch (error) { errors.push({ transition, error }); }
    }
    if (errors.length) {
      errors.sort((a, b) => utf8Compare(a.transition.name, b.transition.name));
      const runtime = new RuntimeError('GUARD_EVALUATION_ERROR', '一つ以上のGuard評価に失敗しました.', errors[0].transition.guard, errors[0].error);
      runtime.relatedLocations = errors.map((item) => candidateDetail(item.transition, 'error', item.error));
      runtime.related = runtime.relatedLocations.map((item) => ({ transitionId: item.transitionId, code: item.code }));
      runtime.transitionIds = runtime.relatedLocations.map((item) => item.transitionId);
      throw runtime;
    }
    const enabled = evaluated.filter((item) => item.enabled);
    if (enabled.length === 0) return { transition: null, code: trigger.kind === 'auto' ? 'STABLE' : 'EVENT_GUARD_REJECTED', candidates: evaluated };
    enabled.sort((a, b) => compareCandidate(b.transition, a.transition));
    const best = enabled[0];
    const tied = enabled.filter((item) => compareCandidate(item.transition, best.transition) === 0);
    if (tied.length > 1) {
      tied.sort((a, b) => utf8Compare(a.transition.name, b.transition.name));
      const error = new RuntimeError('TRANSITION_AMBIGUOUS', '最上位の遷移が複数あります。', tied[0].transition);
      error.relatedLocations = tied.map((item) => candidateDetail(item.transition, true));
      error.related = error.relatedLocations.map((item) => item.transitionId);
      error.transitionIds = error.relatedLocations.map((item) => item.transitionId); throw error;
    }
    return { transition: best.transition, code: 'OK', candidates: evaluated };
  }

  triggerMatches(declared, actual) {
    if (actual.kind === 'auto') return declared.kind === 'AutoTrigger';
    if (actual.kind === 'event') return declared.kind === 'EventTrigger' && declared.event === actual.name;
    return declared.kind === 'TimeoutTrigger' && declared.timer.join('.') === actual.timer;
  }

  sourceMatches(source, leaf) {
    if (source.kind === 'GlobalWildcardSource') return true;
    const base = source.path.join('.');
    if (source.kind === 'DescendantWildcardSource') return leaf.startsWith(`${base}.`);
    return leaf === base || leaf.startsWith(`${base}.`);
  }

  executeTransition(work, transition, parameters, trace, counter) {
    counter.transitions += 1;
    if (counter.transitions > this.ir.limits.microsteps) throw new RuntimeError('RESOURCE_MICROSTEPS', `一macrostepの遷移数が${this.ir.limits.microsteps}を超えました。`, transition);
    if (transition.transitionKind === 'internal') {
      executeBlock(transition.action, work, parameters, counter);
    } else {
      const leafParts = work.leafState.split('.');
      const sourceParts = transition.source.kind === 'StateSource' ? transition.source.path : leafParts;
      const targetParts = transition.target;
      let common = 0;
      while (common < sourceParts.length && common < targetParts.length && sourceParts[common] === targetParts[common]) common += 1;
      if (common === sourceParts.length) common -= 1;
      const boundaryDepth = Math.max(0, common);
      for (let depth = leafParts.length; depth > boundaryDepth; depth -= 1) this.exitState(work, leafParts.slice(0, depth).join('.'), parameters, trace, counter);
      executeBlock(transition.action, work, parameters, counter);
      for (let depth = boundaryDepth + 1; depth <= targetParts.length; depth += 1) this.enterState(work, targetParts.slice(0, depth).join('.'), parameters, trace, counter);
      let target = targetParts.join('.');
      while (this.childInitial(target)) { target = `${target}.${this.childInitial(target)}`; this.enterState(work, target, parameters, trace, counter); }
      work.leafState = target;
    }
    work.transitionCoverage.add(transition.name);
    trace.push(Object.freeze({ phase: 'transition', transitionId: transition.name, leafState: work.leafState }));
  }

  enterState(work, name, parameters, trace, counter) {
    const state = this.states.get(name); if (!state) throw new RuntimeError('ENGINE_INTERNAL', `状態${name}がIRにありません。`);
    const entry = state.declaration.members.find((item) => item.kind === 'Lifecycle' && item.lifecycle === 'entry');
    executeBlock(entry?.body, work, parameters, counter); work.stateCoverage.add(name); trace.push(Object.freeze({ phase: 'entry', stateId: name }));
  }

  exitState(work, name, parameters, trace, counter) {
    const state = this.states.get(name); const exit = state.declaration.members.find((item) => item.kind === 'Lifecycle' && item.lifecycle === 'exit');
    executeBlock(exit?.body, work, parameters, counter);
    for (const timerName of work.timers.keys()) if (timerName.startsWith(`${name}.`)) work.timers.set(timerName, { running: false, deadline: 0 });
    trace.push(Object.freeze({ phase: 'exit', stateId: name }));
  }

  checkInvariants(work, counter = this.newCounter()) {
    for (const name of activePath(work.leafState)) {
      const state = this.states.get(name); const invariant = state.declaration.members.find((item) => item.kind === 'Invariant');
      if (invariant) {
        try { if (!evaluate(invariant.expression, work, new Map(), counter).value) throw new RuntimeError('INVARIANT_FALSE', `${name}のInvariant${invariant.label ? " " + invariant.label : ""}がfalseです。`, invariant.expression); }
        catch (error) { if (error.code === 'INVARIANT_FALSE') throw error; throw new RuntimeError('INVARIANT_EVALUATION_ERROR', `${name}のInvariant評価に失敗しました: ${error.message}`, invariant.expression, error); }
      }
    }
  }

  initialPath() {
    if (!this.ir.modelInitial) throw new RuntimeError('MODEL_INITIAL_MISSING', 'model initialがありません。');
    const path = [this.ir.modelInitial]; let current = this.ir.modelInitial;
    while (this.childInitial(current)) { current = `${current}.${this.childInitial(current)}`; path.push(current); }
    return path;
  }
  childInitial(stateName) { return this.states.get(stateName)?.initial || null; }

  validateEvent(name, args) {
    const event = this.events.get(name); if (!event) throw new RuntimeRejection('EVENT_UNKNOWN', `イベント${name}は未定義です。`);
    const supplied = Object.keys(args || {}); const expected = new Set(event.parameters.map((item) => item.name));
    for (const parameter of event.parameters) if (!Object.hasOwn(args, parameter.name)) throw new RuntimeRejection('EVENT_ARGUMENT_MISSING', `引数${parameter.name}がありません。`);
    for (const key of supplied) if (!expected.has(key)) throw new RuntimeRejection('EVENT_ARGUMENT_EXTRA', `余分な引数${key}があります。`);
    return new Map(event.parameters.map((parameter) => [parameter.name, this.coerceValue(parameter.type, args[parameter.name], parameter.name, 'event')]));
  }

  applyInputs(work, patch) {
    if (!patch || typeof patch !== 'object' || Array.isArray(patch)) throw new RuntimeRejection('TYPE_MISMATCH', 'input patchはオブジェクトで指定します。');
    for (const [name, value] of Object.entries(patch)) {
      const definition = this.valueDefs.get(name);
      if (!definition || definition.storage !== 'input') throw new RuntimeRejection('TYPE_NOT_ASSIGNABLE', `${name}はinputではありません。`);
      work.inputs.set(name, this.coerceValue(definition.type, value, name, 'input'));
    }
  }

  coerceValue(type, value, name, context = 'event') {
    const raw = value && typeof value === 'object' && Object.hasOwn(value, 'type') ? value.value : value;
    const suppliedType = value && typeof value === 'object' && Object.hasOwn(value, 'type') ? value.type : null;
    const typeCode = context === 'event' ? 'EVENT_ARGUMENT_TYPE' : context === 'restore' ? 'SNAPSHOT_TYPE' : 'TYPE_MISMATCH';
    if (suppliedType && suppliedType !== type) throw new RuntimeRejection(typeCode, `${name}は${type}が必要です。`);
    if (type === 'bool' && typeof raw === 'boolean') return freezeTyped(type, raw);
    if (type === 'int' && Number.isSafeInteger(raw)) return freezeTyped(type, raw);
    if (type === 'real' && typeof raw === 'number' && Number.isFinite(raw)) return freezeTyped(type, Object.is(raw, -0) ? 0 : raw);
    if (type === 'string' && typeof raw === 'string') return freezeTyped(type, raw);
    if (type === 'duration' && Number.isSafeInteger(raw) && raw >= 0) return freezeTyped(type, raw);
    if (this.enums.get(type)?.has(raw)) return freezeTyped(type, raw);
    throw new RuntimeRejection(typeCode, `${name}の値は${type}ではありません。`);
  }

  newRuntime() {
    const inputs = new Map(); const variables = new Map(); const constants = new Map();
    for (const definition of this.ir.values) {
      if (definition.storage === 'input') inputs.set(definition.name, definition.initial);
      else if (definition.storage === 'var') variables.set(definition.name, definition.initial);
      else constants.set(definition.name, definition.initial);
    }
    return { modelDigest: this.modelDigest, leafState: '', inputs, variables, constants, logicalTime: 0, timers: new Map(this.ir.timers.map((item) => [item.name, { running: false, deadline: 0 }])), macrostepCount: 0, stateCoverage: new Set(), transitionCoverage: new Set(), historyCursor: 0 };
  }

  newCounter() {
    const counter = { transitions: 0, evaluations: 0 };
    counter.consume = (node) => {
      counter.evaluations += 1;
      if (counter.evaluations > this.ir.limits.evaluations) throw new RuntimeError('RESOURCE_EVALUATIONS', `一macrostepの評価ノード数が${this.ir.limits.evaluations}を超えました。`, node);
    };
    return counter;
  }

  stateForDigest(work) { return { ...work, modelDigest: this.modelDigest }; }
  freezeSnapshot(work, historyCursor) { const clone = cloneRuntime({ ...work, snapshotVersion: VERSIONS.snapshot, historyCursor }); clone.snapshotDigest = snapshotDigest(clone); return deepFreezeRuntime(clone); }
  getSnapshot() { return this.committed ? cloneRuntime(this.committed) : null; }
  getJournal() { return this.journal.export(); }
  getJournalLength() { return this.journal.entries.length; }
  getJournalEntry(index) { return this.journal.getEntry(index); }
  exportSession() {
    if (!this.committed) throw new RuntimeRejection('ENGINE_NOT_STARTED', '保存できる確定状態がありません。');
    return encodeSession(this.modelDigest, this.committed, this.journal);
  }
  importSession(text) {
    if (this.control === 'Busy') return this.rejection('ENGINE_BUSY');
    try {
      const decoded = decodeSession(text, this.modelDigest);
      const validator = new V53Engine(this.compilation);
      const result = validator.restore(decoded.snapshot);
      if (!result.ok) return result;
      const replayed = require('./replay.cjs').replayEngine(this.compilation, decoded.journal);
      if (replayed.getSnapshot()?.snapshotDigest !== decoded.snapshot.snapshotDigest) return this.rejection('SESSION_JOURNAL_MISMATCH');
      // Retain the replayed history and control state so subsequent Undo/Redo and
      // dispatch operations remain reproducible from the imported Journal.
      for (const key of ['committed', 'history', 'historyCursor', 'control', 'lastDiagnostic', 'journal']) this[key] = replayed[key];
      return this.success('OK', this.committed, []);
    } catch (error) {
      return this.rejection(error.code || 'SESSION_FORMAT');
    }
  }
  committedDigest() { return this.committed ? semanticStateDigest(this.stateForDigest(this.committed)) : ''; }
  hasSnapshotTypeError(snapshot) {
    if (!snapshot || typeof snapshot !== 'object') return false;
    for (const definition of this.ir.values) {
      const collection = definition.storage === 'input' ? snapshot.inputs : definition.storage === 'var' ? snapshot.variables : snapshot.constants;
      if (!(collection instanceof Map) || !collection.has(definition.name)) continue;
      try { this.coerceValue(definition.type, collection.get(definition.name), definition.name, 'restore'); }
      catch (error) { if (error instanceof RuntimeRejection) return true; throw error; }
    }
    return false;
  }
  recordOperation(operation, beforeDigest, result) {
    const resultClass = result.ok ? 'success' : result.rejected ? 'rejection' : 'failure';
    this.journal.append({ operation, resultClass, diagnosticCode: result.ok ? '' : result.code, beforeDigest, afterDigest: this.committedDigest() });
    return result;
  }

  restore(snapshot) {
    // F-01: canonical化不能なSnapshotはJournalに記録せず即座に拒否する
    try { if (this.hasSnapshotTypeError(snapshot)) return this.rejection('SNAPSHOT_TYPE'); }
    catch { return this.rejection('SNAPSHOT_FORMAT'); }
    let operation;
    try { operation = { kind: 'restore', snapshot: snapshotToDto(snapshot) }; canonicalOperation(operation); }
    catch { return this.rejection('SNAPSHOT_FORMAT'); }
    const before = this.committedDigest();
    if (this.control === 'Busy') return this.recordOperation(operation, before, this.rejection('ENGINE_BUSY'));
    const previousControl = this.control;
    try {
      if (!snapshot || snapshot.modelDigest !== this.modelDigest) throw new RuntimeRejection('SNAPSHOT_MODEL_MISMATCH', 'SnapshotのmodelDigestが一致しません。');
      if (snapshot.snapshotVersion !== VERSIONS.snapshot) throw new RuntimeRejection('SNAPSHOT_VERSION', 'Snapshotの版が一致しません。');
      // F-02: digest検査前にSnapshot構造・型検査を実施する
      if (typeof snapshot.snapshotDigest !== 'string') throw new RuntimeRejection('SNAPSHOT_FORMAT', 'SnapshotのsnapshotDigestが文字列ではありません。');
      if (!Number.isSafeInteger(snapshot.logicalTime) || snapshot.logicalTime < 0) throw new RuntimeRejection('SNAPSHOT_FORMAT', 'SnapshotのlogicalTimeが不正です。');
      if (!this.states.has(snapshot.leafState)) throw new RuntimeRejection('SNAPSHOT_PATH', 'Snapshotの葉状態が存在しません。');
      if (this.ir.states.some(state => state.parent === snapshot.leafState)) throw new RuntimeRejection('SNAPSHOT_PATH', 'Snapshotの状態は葉である必要があります。');
      if (!Number.isSafeInteger(snapshot.macrostepCount) || snapshot.macrostepCount < 0 || !Number.isSafeInteger(snapshot.historyCursor) || snapshot.historyCursor < 0
          || [...snapshot.stateCoverage].some(name => !this.states.has(name)) || [...snapshot.transitionCoverage].some(name => !this.ir.transitions.some(t => t.name === name))) throw new RuntimeRejection('SNAPSHOT_FORMAT', 'Snapshotの計数またはカバレッジが不正です。');
      const work = cloneRuntime(snapshot);
      const expectedCounts = {
        input: this.ir.values.filter((item) => item.storage === 'input').length,
        var: this.ir.values.filter((item) => item.storage === 'var').length,
        const: this.ir.values.filter((item) => item.storage === 'const').length,
      };
      if (work.inputs.size !== expectedCounts.input || work.variables.size !== expectedCounts.var || work.constants.size !== expectedCounts.const) throw new RuntimeRejection('SNAPSHOT_TYPE', 'Snapshotの値集合がモデルと一致しません。');
      for (const definition of this.ir.values) {
        const collection = definition.storage === 'input' ? work.inputs : definition.storage === 'var' ? work.variables : work.constants;
        if (!collection.has(definition.name)) throw new RuntimeRejection('SNAPSHOT_TYPE', `${definition.name}がSnapshotにありません。`);
        const value = collection.get(definition.name);
        try { collection.set(definition.name, this.coerceValue(definition.type, value, definition.name, 'restore')); }
        catch (error) { if (error instanceof RuntimeRejection) throw new RuntimeRejection('SNAPSHOT_TYPE', `${definition.name}の型が不正です。`); throw error; }
      }
      for (const definition of this.ir.values.filter((item) => item.storage === 'const')) {
        const actual=work.constants.get(definition.name), expected=definition.initial;
        if (!actual || actual.type!==expected.type || !Object.is(actual.value,expected.value)) throw new RuntimeRejection('SNAPSHOT_TYPE', `${definition.name}のconst値がモデルと一致しません。`);
        work.constants.set(definition.name, expected);
      }
      if (work.timers.size !== this.ir.timers.length) throw new RuntimeRejection('SNAPSHOT_TIMER', 'Snapshotのタイマー数が一致しません。');
      for (const timer of this.ir.timers) {
        const value = work.timers.get(timer.name);
        if (!value || typeof value.running !== 'boolean' || !Number.isSafeInteger(value.deadline) || value.deadline < 0 || (!value.running && value.deadline !== 0)
            || (value.running && (value.deadline < work.logicalTime || !activePath(work.leafState).includes(timer.owner)))) throw new RuntimeRejection('SNAPSHOT_TIMER', `${timer.name}の保存値が不正です。`);
      }
      // F-02: 全型検査後にdigest検査を実施する
      if (snapshot.snapshotDigest !== snapshotDigest(snapshot)) throw new RuntimeRejection('SNAPSHOT_FORMAT', 'Snapshotのdigestが一致しません。');
      const counter = this.newCounter();
      this.checkInvariants(work, counter);
      const auto = this.resolve(work, { kind: 'auto' }, new Map(), counter);
      if (auto.transition) throw new RuntimeRejection('SNAPSHOT_UNSTABLE', 'Snapshotではauto遷移が成立します。');
      const restored = this.freezeSnapshot(work, 0);
      this.committed = restored; this.history = [restored]; this.historyCursor = 0; this.control = 'Idle'; this.lastDiagnostic = null;
      return this.recordOperation(operation, before, this.success('OK', restored, []));
    } catch (error) {
      this.control = previousControl;
      if (error instanceof RuntimeRejection) return this.recordOperation(operation, before, this.rejection(error.code));
      return this.recordOperation(operation, before, this.operationError(error, [], false));
    }
  }

  undo() {
    const operation = { kind: 'undo' }; const before = this.committedDigest();
    if (this.control === 'Busy') return this.recordOperation(operation, before, this.rejection('ENGINE_BUSY'));
    if (this.historyCursor <= 0) return this.recordOperation(operation, before, this.rejection('HISTORY_EMPTY'));
    this.historyCursor -= 1; this.committed = this.history[this.historyCursor]; this.control = 'Idle'; return this.recordOperation(operation, before, this.success('OK', this.committed, []));
  }
  redo() {
    const operation = { kind: 'redo' }; const before = this.committedDigest();
    if (this.control === 'Busy') return this.recordOperation(operation, before, this.rejection('ENGINE_BUSY'));
    if (this.historyCursor + 1 >= this.history.length) return this.recordOperation(operation, before, this.rejection('REDO_EMPTY'));
    this.historyCursor += 1; this.committed = this.history[this.historyCursor]; this.control = 'Idle'; return this.recordOperation(operation, before, this.success('OK', this.committed, []));
  }

  success(code, snapshot, trace) { return Object.freeze({ ok: true, code, state: snapshot.leafState, snapshot: cloneRuntime(snapshot), trace: Object.freeze([...trace]) }); }
  rejection(code) { return Object.freeze({ ok: false, rejected: true, code, state: this.committed?.leafState || null }); }
  failure(error, trace) { this.control = 'Error_Lock'; return this.operationError(error, trace, true); }
  operationError(error, trace, locked) {
    const runtime = error instanceof RuntimeError ? error : new RuntimeError('ENGINE_INTERNAL', error.message, null, error);
    const node = runtime.node;
    const related = Object.freeze([...(runtime.related || [])].map((item) => item && typeof item === 'object' ? Object.freeze({ ...item }) : item));
    const relatedLocations = Object.freeze([...(runtime.relatedLocations || [])].map((item) => Object.freeze({ ...item })));
    const diagnostic = Object.freeze({
      code: runtime.code, severity: 'error', phase: diagnosticPhase(runtime.code), documentRevision: this.documentRevisions[node?.file] || this.documentRevision,
      file: node?.file || '<runtime>', startOffset: node?.span?.start || 0, endOffset: node?.span?.end || 0,
      message: runtime.message, related, relatedLocations,
      transitionIds: Object.freeze([...(runtime.transitionIds || relatedLocations.map((item) => item.transitionId).filter(Boolean))]),
      state: this.committed?.leafState || null, committedDigest: this.committedDigest(),
    });
    this.lastDiagnostic = diagnostic;
    return Object.freeze({ ok: false, rejected: false, code: runtime.code, diagnostic, errorLocked: locked, state: this.committed?.leafState || null, trace: Object.freeze([...trace]) });
  }
}

class RuntimeRejection extends RuntimeError {}

function compareCandidate(a, b) {
  const priority = PRIORITY[a.priority] - PRIORITY[b.priority]; if (priority) return priority;
  const as = specificity(a.source); const bs = specificity(b.source);
  return as.depth - bs.depth || as.normal - bs.normal;
}
function specificity(source) { if (source.kind === 'GlobalWildcardSource') return { depth: 0, normal: 0 }; return { depth: source.path.length, normal: source.kind === 'StateSource' ? 1 : 0 }; }
function candidateDetail(transition, guardResult, error = null) {
  const rank = specificity(transition.source);
  return {
    transitionId: transition.name, source: sourceDisplay(transition.source), priority: transition.priority,
    specificity: Object.freeze({ depth: rank.depth, exactSource: Boolean(rank.normal) }), guardResult,
    code: error?.code || null, message: error?.message || null, file: transition.file || '<memory>',
    startOffset: transition.span?.start || 0, endOffset: transition.span?.end || 0,
  };
}
function sourceDisplay(source) { return source.kind === 'GlobalWildcardSource' ? '*' : `${source.path.join('.')}${source.kind === 'DescendantWildcardSource' ? '.*' : ''}`; }
function diagnosticPhase(code) {
  if (code === 'GUARD_EVALUATION_ERROR' || code === 'TRANSITION_AMBIGUOUS') return 'resolve';
  if (code.startsWith('INVARIANT_')) return 'invariant';
  if (code.startsWith('RESOURCE_')) return 'resource';
  if (code.startsWith('EVENT_')) return 'event';
  if (code.startsWith('EVAL_')) return 'evaluate';
  return 'runtime';
}
function activePath(leaf) { const parts = leaf.split('.'); return parts.map((_, index) => parts.slice(0, index + 1).join('.')); }
function freezeTyped(type, value) { return Object.freeze({ type, value }); }
function cloneMap(map, cloneValue = (value) => value) { return new Map([...map].map(([key, value]) => [key, cloneValue(value)])); }
function cloneRuntime(value) {
  return {
    snapshotVersion: value.snapshotVersion, modelDigest: value.modelDigest, leafState: value.leafState,
    inputs: cloneMap(value.inputs), variables: cloneMap(value.variables), constants: cloneMap(value.constants),
    logicalTime: value.logicalTime, timers: cloneMap(value.timers, (timer) => ({ ...timer })),
    macrostepCount: value.macrostepCount, stateCoverage: new Set(value.stateCoverage), transitionCoverage: new Set(value.transitionCoverage),
    historyCursor: value.historyCursor || 0, snapshotDigest: value.snapshotDigest,
  };
}
function deepFreezeRuntime(runtime) {
  for (const value of runtime.inputs.values()) Object.freeze(value);
  for (const value of runtime.variables.values()) Object.freeze(value);
  for (const value of runtime.constants.values()) Object.freeze(value);
  for (const value of runtime.timers.values()) Object.freeze(value);
  return Object.freeze(runtime);
}
function runtimeEqual(a, b) {
  if (a.leafState !== b.leafState || a.logicalTime !== b.logicalTime) return false;
  for (const key of ['inputs', 'variables', 'timers']) {
    if (a[key].size !== b[key].size) return false;
    for (const [name, value] of a[key]) {
      if (!b[key].has(name)) return false;
      const other = b[key].get(name);
      // Compare the closed semantic fields, independently of object key order.
      // V53 normalizes -0 to +0 and rejects non-finite numeric values.
      if (key === 'timers') {
        if (value.running !== other.running || value.deadline !== other.deadline) return false;
      } else if (value.type !== other.type || value.value !== other.value) return false;
    }
  }
  return true;
}
function utf8Compare(a, b) { return Buffer.from(a, 'utf8').compare(Buffer.from(b, 'utf8')); }
// F-01: fallback除去 — canonical化不能なrestoreはrestore()側で事前拒否される
function restoreJournalOperation(snapshot) {
  const operation = { kind: 'restore', snapshot: snapshotToDto(snapshot) };
  canonicalOperation(operation);
  return operation;
}

module.exports = { V53Engine, RuntimeError, RuntimeRejection, PRIORITY, activePath, compareCandidate };

},
"./index.cjs":function(module,exports,require){
'use strict';
const { VERSIONS } = require('./versions.cjs');
const { decodeSource } = require('./source.cjs');

const { tokenize, validateUnicode } = require('./lexer.cjs');
const { Parser, parse, PARSER_DEPTH_LIMIT } = require('./parser.cjs');
const { DppDiagnosticError } = require('./diagnostic.cjs');
const { analyze, RESERVED } = require('./semantic.cjs');
const { compileSource, compilePackage } = require('./compiler.cjs');
const { LIMITS, checkResources, expressionMetric } = require('./resources.cjs');
const { evaluateConstants, evaluateExpression, ConstantEvaluationError } = require('./constants.cjs');
const canonical = require('./canonical.cjs');
const { V53Engine, RuntimeError, RuntimeRejection, PRIORITY, activePath, compareCandidate } = require('./engine.cjs');
const { Journal, JournalError, GENESIS, digestEntry, canonicalValue, canonicalOperation, validateHeader } = require('./journal.cjs');
const { SessionError, exportSession, importSession, snapshotToDto, dtoToSnapshot, digestSession } = require('./session.cjs');
const { TestRunnerError, runCases, execute, compareResult } = require('./test-runner.cjs');
const { ReplayError, replayJournal } = require('./replay.cjs');
const { compileTestSuite, OPERATIONS } = require('./test-format.cjs');
const { buildDiagramLayout, parentName, sourceName: diagramSourceName, triggerName: diagramTriggerName } = require('./diagram.cjs');
const { buildSourceIndex, findSourceEntry, sourceEntryAt } = require('./source-index.cjs');
const { decodeVectorInput, runCp1Vectors } = require('./cp1-conformance.cjs');
const { withinTolerance, runMathVectors } = require('./math-conformance.cjs');

const compile = compileSource;

module.exports = { VERSIONS, tokenize, validateUnicode, Parser, parse, PARSER_DEPTH_LIMIT, analyze, compile, compileSource, compilePackage, RESERVED, LIMITS, checkResources, expressionMetric, evaluateConstants, evaluateExpression, ConstantEvaluationError, DppDiagnosticError, V53Engine, RuntimeError, RuntimeRejection, PRIORITY, activePath, compareCandidate, Journal, JournalError, GENESIS, digestEntry, canonicalValue, canonicalOperation, validateHeader, SessionError, exportSession, importSession, snapshotToDto, dtoToSnapshot, digestSession, TestRunnerError, runCases, ReplayError, replayJournal, compileTestSuite, OPERATIONS, buildDiagramLayout, parentName, diagramSourceName, diagramTriggerName, buildSourceIndex, findSourceEntry, sourceEntryAt, decodeVectorInput, runCp1Vectors, withinTolerance, runMathVectors, ...canonical };

module.exports.decodeSource = decodeSource;
module.exports.parseJsonUnique = require('./json.cjs').parseJsonUnique;
module.exports.executeTestOperation = execute;
module.exports.compareTestResult = compareResult;

},
"./journal.cjs":function(module,exports,require){
'use strict';

const { encode, hexDigest, record, sequence, typed } = require('./canonical.cjs');
const { VERSIONS } = require('./versions.cjs');
const { LIMITS } = require('./resources.cjs');
const { closed, scalar, canonicalSnapshotDto } = require('./wire.cjs');

const GENESIS = '0'.repeat(64);

class JournalError extends Error {
  constructor(code, message) { super(message); this.name = 'JournalError'; this.code = code; }
}

class Journal {
  constructor(header) {
    this.header = detached({ formatVersion: VERSIONS.journal, languageVersion: VERSIONS.language, semanticsVersion: VERSIONS.semantics, numericProfile: VERSIONS.numericProfile, limits: { ...LIMITS }, initialOperation: { kind: 'origin', state: 'NotStarted' }, ...header });
    this.entries = [];
    validateHeader(this.header);
  }

  append(entry) {
    encode(canonicalOperation(entry.operation));
    const normalized = {
      operationIndex: this.entries.length,
      operation: detached(entry.operation),
      resultClass: entry.resultClass,
      diagnosticCode: entry.diagnosticCode || '',
      beforeDigest: entry.beforeDigest || '',
      afterDigest: entry.afterDigest || '',
      previousEntryDigest: this.entries.at(-1)?.entryDigest || GENESIS,
    };
    const stored = Object.freeze({ ...normalized, entryDigest: digestEntry(normalized) });
    this.entries.push(stored);
    return detached(stored);
  }

  export() { return detached({ formatVersion: VERSIONS.journal, header: this.header, entries: this.entries }); }
  getEntry(index) { return detached(this.entries[index]); }

  static validate(value) {
    try { closed(value, ['formatVersion', 'header', 'entries']); } catch { throw new JournalError('JOURNAL_FORMAT', 'Journal recordが不正です。'); }
    if (!value || value.formatVersion !== VERSIONS.journal || !Array.isArray(value.entries)) throw new JournalError('JOURNAL_FORMAT', 'Journal形式が不正です。');
    validateHeader(value.header);
    let previous = GENESIS;
    value.entries.forEach((entry, index) => {
      try {
        closed(entry, ['operationIndex', 'operation', 'resultClass', 'diagnosticCode', 'beforeDigest', 'afterDigest', 'previousEntryDigest', 'entryDigest']);
        if (!['success', 'rejection', 'failure'].includes(entry.resultClass) || typeof entry.diagnosticCode !== 'string'
            || ![entry.beforeDigest, entry.afterDigest].every(x => typeof x === 'string' && (x === '' || /^[0-9a-f]{64}$/.test(x)))) throw new TypeError();
      } catch { throw new JournalError('JOURNAL_FORMAT', 'Journal Entryが不正です。'); }
      if (entry.operationIndex !== index || entry.previousEntryDigest !== previous) throw new JournalError('JOURNAL_CHAIN', `Journal entry ${index}の連鎖が不正です。`);
      const expected = digestEntry(entry);
      if (entry.entryDigest !== expected) throw new JournalError('JOURNAL_CHAIN', `Journal entry ${index}のdigest連鎖が一致しません。`);
      previous = entry.entryDigest;
    });
    return detached(value);
  }

  static from(value) {
    const validated = Journal.validate(value); const journal = new Journal(validated.header);
    journal.entries = validated.entries.map((entry) => Object.freeze(detached(entry)));
    return journal;
  }
}

function digestEntry(entry) {
  return hexDigest(encode(record('V53.JournalEntry.2', [
    entry.operationIndex, canonicalOperation(entry.operation), entry.resultClass,
    entry.diagnosticCode || '', entry.beforeDigest || '', entry.afterDigest || '', entry.previousEntryDigest,
  ])));
}

function canonicalOperation(operation) {
  try {
    const schemas = { start: ['inputs'], dispatch: ['event', 'arguments', 'inputs'], setInputs: ['inputs'], advance: ['duration'], undo: [], redo: [], restore: ['snapshot', 'snapshotDigest'] };
    if (!operation || !Object.hasOwn(schemas, operation.kind)) throw new TypeError('未定義の操作です。');
    closed(operation, ['kind'], schemas[operation.kind]);
    const map = (value = {}) => {
      if (!value || typeof value !== 'object' || Array.isArray(value)) throw new TypeError('値mapが必要です。');
      closed(value, [], Object.keys(value));
      return record('TypedMap', Object.keys(value).sort(utf8Compare).map(key => record('Entry', [key, canonicalValue(value[key])])));
    };
    let fields;
    switch (operation.kind) {
      case 'start': case 'setInputs': fields = [map(operation.inputs)]; break;
      case 'dispatch':
        if (typeof operation.event !== 'string') throw new TypeError('event名が必要です。');
        fields = [operation.event, map(operation.arguments), operation.inputs !== undefined, map(operation.inputs)]; break;
      case 'advance': fields = [canonicalValue(operation.duration)]; break;
      case 'undo': case 'redo': fields = []; break;
      case 'restore': {
        const digest = operation.snapshot?.snapshotDigest ?? operation.snapshotDigest ?? '';
        if (typeof digest !== 'string' || (operation.snapshotDigest !== undefined && operation.snapshot && operation.snapshotDigest !== digest)) throw new TypeError('Restore digestが不一致です。');
        fields = [digest, operation.snapshot !== undefined, operation.snapshot !== undefined ? canonicalSnapshotDto(operation.snapshot) : sequence([])]; break;
      }
    }
    const result = record(`V53.Operation.${operation.kind}.2`, fields);
    encode(result);
    return result;
  } catch (error) { throw new JournalError('JOURNAL_VALUE', error.message); }
}
function validateHeader(header) {
  try { closed(header, ['formatVersion', 'languageVersion', 'semanticsVersion', 'numericProfile', 'limits', 'modelDigest', 'initialOperation']); closed(header.limits, Object.keys(LIMITS)); }
  catch { throw new JournalError('JOURNAL_FORMAT', 'Journal Headerが不正です。'); }
  const limitsValid = header?.limits && typeof header.limits === 'object' && !Array.isArray(header.limits)
    && Object.keys(LIMITS).every((key) => Number.isSafeInteger(header.limits[key]) && header.limits[key] >= 0);
  const initialValid = header?.initialOperation?.kind === 'origin'
    && header.initialOperation.state === 'NotStarted'
    && Object.keys(header.initialOperation).every((key) => key === 'kind' || key === 'state');
  const valid = header && header.formatVersion === VERSIONS.journal && header.languageVersion === VERSIONS.language
    && header.semanticsVersion === VERSIONS.semantics && [VERSIONS.numericProfile, 'finite-binary64-safe-int-basic-math'].includes(header.numericProfile)
    && limitsValid && /^[0-9a-f]{64}$/.test(header.modelDigest || '') && initialValid;
  if (!valid) throw new JournalError('JOURNAL_FORMAT', 'Journal Headerが不正です。');
}

function canonicalValue(value) {
  try { return scalar(value); } catch (error) { throw new JournalError('JOURNAL_VALUE', error.message); }
}

function detached(value) { return value === undefined ? undefined : JSON.parse(JSON.stringify(value)); }
function utf8Compare(a, b) { return Buffer.from(a, 'utf8').compare(Buffer.from(b, 'utf8')); }

module.exports = { Journal, JournalError, GENESIS, digestEntry, canonicalValue, canonicalOperation, validateHeader };

},
"./json.cjs":function(module,exports,require){
'use strict';

// Validate duplicate member names before JSON.parse discards their occurrences.
function parseJsonUnique(text, duplicateCode = 'JSON_DUPLICATE_KEY') {
  const parsed = JSON.parse(text);
  let at = 0;
  const space = () => { while (/\s/.test(text[at] || '') && at < text.length) at++; };
  const string = () => {
    const start = at++;
    while (text[at] !== '"') { if (text[at] === '\\') at++; at++; }
    at++;
    return JSON.parse(text.slice(start, at));
  };
  const value = (depth, path) => {
    if (depth > 128) throw Object.assign(new Error('JSONの階層が上限を超えています。'), { code: 'JSON_DEPTH' });
    space();
    if (text[at] === '"') { string(); return; }
    if (text[at] === '{') {
      at++; space(); const keys = new Set();
      if (text[at] !== '}') while (true) {
        space(); const key = string();
        if (keys.has(key)) throw Object.assign(new Error(`JSONキーが重複しています: ${key}`), { code: path.at(-1) === 'arguments' ? 'EVENT_ARGUMENT_DUPLICATE' : duplicateCode });
        keys.add(key); space(); at++; value(depth + 1, [...path, key]); space();
        if (text[at] !== ',') break;
        at++;
      }
      at++; return;
    }
    if (text[at] === '[') {
      at++; space();
      if (text[at] !== ']') while (true) { value(depth + 1, path); space(); if (text[at] !== ',') break; at++; }
      at++; return;
    }
    while (at < text.length && !/[\s,}\]]/.test(text[at])) at++;
  };
  value(0, []);
  return parsed;
}
module.exports = { parseJsonUnique };

},
"./lexer.cjs":function(module,exports,require){
'use strict';

const { fail } = require('./diagnostic.cjs');

const TWO_CHAR = new Set(['<=', '>=', '==', '!=']);
const SINGLE_CHAR = new Set(['{', '}', '(', ')', ':', ';', ',', '.', '+', '-', '*', '/', '%', '=', '<', '>']);

function isNameStart(ch) { return /[A-Za-z_]/.test(ch); }
function isNamePart(ch) { return /[A-Za-z0-9_]/.test(ch); }
function isDigit(ch) { return ch >= '0' && ch <= '9'; }

function validateUnicode(source) {
  for (let i = 0; i < source.length; i += 1) {
    const code = source.charCodeAt(i);
    if (code >= 0xd800 && code <= 0xdbff) {
      const next = source.charCodeAt(i + 1);
      if (!(next >= 0xdc00 && next <= 0xdfff)) {
        fail('LEX_LONE_SURROGATE', 'lex', '上位サロゲートに対応する下位サロゲートがありません。', i);
      }
      i += 1;
    } else if (code >= 0xdc00 && code <= 0xdfff) {
      fail('LEX_LONE_SURROGATE', 'lex', '対応する上位サロゲートがない下位サロゲートです。', i);
    }
  }
}

function tokenize(source) {
  if (typeof source !== 'string') throw new TypeError('source must be a string');
  validateUnicode(source);
  const tokens = [];
  let i = source.charCodeAt(0) === 0xfeff ? 1 : 0;

  const push = (kind, start, end, value = source.slice(start, end)) => {
    tokens.push(Object.freeze({ kind, value, lexeme: source.slice(start, end), start, end }));
  };

  while (i < source.length) {
    const ch = source[i];
    if (/\s/u.test(ch)) { i += 1; continue; }

    if (source.startsWith('//', i)) {
      i += 2;
      while (i < source.length && source[i] !== '\n' && source[i] !== '\r') i += 1;
      continue;
    }
    if (source.startsWith('/*', i)) {
      const start = i;
      i += 2;
      const end = source.indexOf('*/', i);
      if (end < 0) fail('LEX_UNTERMINATED_COMMENT', 'lex', 'ブロックコメントが閉じられていません。', start, source.length);
      i = end + 2;
      continue;
    }

    if (ch === '"') {
      const start = i++;
      let value = '';
      let closed = false;
      while (i < source.length) {
        const c = source[i++];
        if (c === '"') { closed = true; break; }
        if (c === '\n' || c === '\r' || c.charCodeAt(0) < 0x20) {
          fail('LEX_UNTERMINATED_STRING', 'lex', '文字列に生の改行または制御文字があります。', start, i);
        }
        if (c === '\\') {
          if (i >= source.length) break;
          const esc = source[i++];
          const escapes = { '"': '"', '\\': '\\', n: '\n', r: '\r', t: '\t' };
          if (!Object.hasOwn(escapes, esc)) fail('LEX_UNKNOWN_ESCAPE', 'lex', `未知のエスケープ \\${esc} です。`, i - 2, i);
          value += escapes[esc];
        } else {
          value += c;
        }
      }
      if (!closed) fail('LEX_UNTERMINATED_STRING', 'lex', '文字列が閉じられていません。', start, source.length);
      push('string', start, i, value);
      continue;
    }

    if (isDigit(ch)) {
      const start = i;
      while (isDigit(source[i])) i += 1;
      let kind = 'int';
      if (source[i] === '.' && isDigit(source[i + 1])) {
        kind = 'real'; i += 1;
        while (isDigit(source[i])) i += 1;
      }
      if (source[i] === 'e' || source[i] === 'E') {
        kind = 'real'; const exponent = i++;
        if (source[i] === '+' || source[i] === '-') i += 1;
        if (!isDigit(source[i])) fail('LEX_INVALID_TOKEN', 'lex', '指数部に数字が必要です。', exponent, i);
        while (isDigit(source[i])) i += 1;
      }
      if (kind === 'int') {
        const units = ['min', 'us', 'ms', 's'];
        const unit = units.find((candidate) => source.startsWith(candidate, i));
        if (unit && !isNamePart(source[i + unit.length] || '')) {
          i += unit.length;
          push('duration', start, i, source.slice(start, i));
          continue;
        }
      }
      if (isNameStart(source[i] || '')) fail('LEX_INVALID_TOKEN', 'lex', '数値の直後に識別子を連結できません。', start, i + 1);
      push(kind, start, i, source.slice(start, i));
      continue;
    }

    if (isNameStart(ch)) {
      const start = i++;
      while (isNamePart(source[i] || '')) i += 1;
      push('word', start, i, source.slice(start, i));
      continue;
    }

    const pair = source.slice(i, i + 2);
    if (TWO_CHAR.has(pair)) { push('symbol', i, i + 2, pair); i += 2; continue; }
    if (SINGLE_CHAR.has(ch)) { push('symbol', i, i + 1, ch); i += 1; continue; }
    fail('LEX_INVALID_TOKEN', 'lex', `使用できない文字 ${JSON.stringify(ch)} です。`, i);
  }

  tokens.push(Object.freeze({ kind: 'eof', value: '<eof>', lexeme: '', start: source.length, end: source.length }));
  return Object.freeze(tokens);
}

module.exports = { tokenize, validateUnicode };

},
"./math-conformance.cjs":function(module,exports,require){
'use strict';

const { compileSource } = require('./compiler.cjs');

function withinTolerance(actual, expected, absTol, relTol) {
  if (absTol === undefined && relTol === undefined) return Object.is(actual, expected) || actual === expected;
  const absolute = absTol ?? 0;
  const relative = relTol ?? 0;
  return Math.abs(actual - expected) <= Math.max(absolute, relative * Math.max(Math.abs(actual), Math.abs(expected)));
}

function runMathVectors(document) {
  if (!document || document.format !== 'V53-Math-TestVectors-1' || !Array.isArray(document.vectors)) {
    return Object.freeze({ ok: false, total: 0, passed: 0, results: Object.freeze([]), failures: Object.freeze([{ id: '<document>', reason: 'VECTOR_FORMAT' }]) });
  }
  const ids = new Set(); const results = []; const failures = [];
  for (const vector of document.vectors) {
    let result;
    try {
      if (!vector || typeof vector.id !== 'string' || ids.has(vector.id)) throw new Error('VECTOR_ID');
      ids.add(vector.id);
      if (!['int', 'real'].includes(vector.type) || typeof vector.expression !== 'string') throw new Error('VECTOR_FORMAT');
      for (const key of ['absTol', 'relTol']) if (vector[key] !== undefined && (!Number.isFinite(vector[key]) || vector[key] < 0)) throw new Error('VECTOR_TOLERANCE');
      const source = `language dpp 1.0; model MathVector { const result: ${vector.type} = ${vector.expression}; initial S; state S {} }`;
      const compilation = compileSource(source);
      if (vector.expectError) {
        const actualCode = compilation.diagnostics[0]?.code || (compilation.ok ? 'OK' : '<missing>');
        const pass = actualCode === vector.expectError;
        result = { id: vector.id, pass, expectedError: vector.expectError, actualError: actualCode };
      } else if (!compilation.ok) {
        result = { id: vector.id, pass: false, actualError: compilation.diagnostics[0]?.code || '<missing>' };
      } else {
        const actual = compilation.constants.get('result')?.value;
        const pass = typeof actual === 'number' && withinTolerance(actual, vector.expected, vector.absTol, vector.relTol);
        result = { id: vector.id, pass, actual, expected: vector.expected, absTol: vector.absTol ?? 0, relTol: vector.relTol ?? 0 };
      }
    } catch (error) {
      result = { id: vector?.id || '<missing>', pass: false, actualError: error.message || error.name };
    }
    const frozen = Object.freeze(result); results.push(frozen);
    if (!frozen.pass) failures.push(Object.freeze({ id: frozen.id, reason: frozen.actualError || 'VALUE_MISMATCH' }));
  }
  return Object.freeze({ ok: failures.length === 0, total: results.length, passed: results.length - failures.length, results: Object.freeze(results), failures: Object.freeze(failures) });
}

module.exports = { withinTolerance, runMathVectors };

},
"./parser.cjs":function(module,exports,require){
'use strict';

const { tokenize } = require('./lexer.cjs');
const { fail } = require('./diagnostic.cjs');

const BUILTINS = new Set(['to_real', 'abs', 'min', 'max', 'floor', 'ceil', 'round', 'sqrt', 'pow', 'sin', 'cos', 'tan']);
const VALUE_TYPES = new Set(['bool', 'int', 'real', 'string', 'duration']);
const PARSER_DEPTH_LIMIT = 256;

class Parser {
  constructor(source) {
    this.source = source;
    this.tokens = tokenize(source);
    this.index = 0;
    this.parseDepth = 0;
    this.expressionDepths = new WeakMap();
  }

  current(offset = 0) { return this.tokens[Math.min(this.index + offset, this.tokens.length - 1)]; }
  at(value) { return this.current().value === value; }
  take() { return this.tokens[this.index++]; }
  match(value) { if (!this.at(value)) return false; this.index += 1; return true; }
  expected(expected, token = this.current()) {
    fail('PARSE_EXPECTED_TOKEN', 'parse', `${expected} が必要ですが ${JSON.stringify(token.lexeme || '<eof>')} が見つかりました。`, token.start, token.end);
  }
  expect(value) { if (!this.at(value)) this.expected(JSON.stringify(value)); return this.take(); }
  expectKind(kind, label = kind) { const token = this.current(); if (token.kind !== kind) this.expected(label, token); return this.take(); }
  expectIdentifier() { return this.expectKind('word', '識別子'); }
  span(start, extra = {}) { return Object.freeze({ ...extra, span: Object.freeze({ start: start.start, end: this.current(-1).end }) }); }
  withDepth(parse) {
    const token = this.current();
    this.parseDepth += 1;
    if (this.parseDepth > PARSER_DEPTH_LIMIT) fail('PARSE_DEPTH_LIMIT', 'parse', `構文の入れ子が上限${PARSER_DEPTH_LIMIT}を超えています。`, token.start, token.end);
    try { return parse(); } finally { this.parseDepth -= 1; }
  }

  parseDocument() {
    const start = this.expect('language');
    this.expect('dpp');
    const version = this.expectKind('real', '言語版 1.0');
    if (version.value !== '1.0') fail('PARSE_UNEXPECTED_TOKEN', 'parse', '対応する言語版は1.0です。', version.start, version.end);
    this.expect(';');
    const imports = [];
    while (this.at('import')) imports.push(this.parseImport());
    const model = this.parseModel();
    if (this.current().kind !== 'eof') fail('PARSE_TRAILING_INPUT', 'parse', 'modelの後に余分な入力があります。', this.current().start, this.current().end);
    return this.span(start, { kind: 'Document', language: 'dpp', version: '1.0', imports, model });
  }

  parseImport() {
    const start = this.expect('import');
    const path = this.expectKind('string', 'importパス文字列');
    this.expect(';');
    return this.span(start, { kind: 'Import', path: path.value });
  }

  parseModel() {
    const start = this.expect('model');
    const name = this.expectIdentifier();
    this.expect('{');
    const declarations = [];
    while (!this.at('}')) {
      if (this.current().kind === 'eof') this.expected('"}"');
      declarations.push(this.parseDeclaration());
    }
    this.expect('}');
    return this.span(start, { kind: 'Model', name: name.value, declarations });
  }

  parseDeclaration() {
    switch (this.current().value) {
      case 'enum': return this.parseEnum();
      case 'input': case 'var': case 'const': return this.parseValueDeclaration();
      case 'event': return this.parseEvent();
      case 'initial': return this.parseInitial();
      case 'state': return this.parseState();
      case 'transition': return this.parseTransition();
      default: this.expected('モデル宣言');
    }
  }

  parseEnum() {
    const start = this.expect('enum');
    const name = this.expectIdentifier();
    this.expect('{');
    const members = [];
    while (!this.at('}')) {
      const member = this.expectIdentifier(); this.expect(';'); members.push(member.value);
    }
    this.expect('}');
    if (members.length === 0) fail('PARSE_EXPECTED_TOKEN', 'parse', 'enumには1個以上の列挙子が必要です。', name.end, this.current(-1).start);
    return this.span(start, { kind: 'EnumDeclaration', name: name.value, members });
  }

  parseType() {
    const token = this.expectIdentifier();
    return Object.freeze({ kind: VALUE_TYPES.has(token.value) ? 'BuiltinType' : 'NamedType', name: token.value, span: { start: token.start, end: token.end } });
  }

  parseValueDeclaration() {
    const start = this.take();
    const name = this.expectIdentifier(); this.expect(':');
    const valueType = this.parseType(); this.expect('=');
    const initializer = this.parseExpression(); this.expect(';');
    return this.span(start, { kind: 'ValueDeclaration', storage: start.value, name: name.value, valueType, initializer });
  }

  parseEvent() {
    const start = this.expect('event');
    const name = this.expectIdentifier();
    const parameters = [];
    if (this.match('(') && !this.at(')')) {
      do {
        const parameter = this.expectIdentifier(); this.expect(':');
        parameters.push(Object.freeze({ name: parameter.value, valueType: this.parseType(), span: { start: parameter.start, end: this.current(-1).end } }));
      } while (this.match(','));
      this.expect(')');
    } else if (this.current(-1).value === '(') {
      this.expect(')');
    }
    this.expect(';');
    return this.span(start, { kind: 'EventDeclaration', name: name.value, parameters });
  }

  parseInitial() {
    const start = this.expect('initial'); const target = this.expectIdentifier(); this.expect(';');
    return this.span(start, { kind: 'InitialDeclaration', target: target.value });
  }

  parseState() { return this.withDepth(() => this.parseStateBody()); }
  parseStateBody() {
    const start = this.expect('state'); const name = this.expectIdentifier(); this.expect('{');
    const members = [];
    while (!this.at('}')) {
      switch (this.current().value) {
        case 'initial': members.push(this.parseInitial()); break;
        case 'state': members.push(this.parseState()); break;
        case 'timer': members.push(this.parseTimer()); break;
        case 'entry': case 'exit': {
          const lifecycle = this.take();
          members.push(this.span(lifecycle, { kind: 'Lifecycle', lifecycle: lifecycle.value, body: this.parseBlock() }));
          break;
        }
        case 'invariant': {
          const invariant = this.take();
          const label = this.current().kind === 'word' && this.current(1).value === ':' ? this.expectIdentifier().value : null;
          if (label !== null) this.expect(':');
          const expression = this.parseExpression(); this.expect(';');
          members.push(this.span(invariant, { kind: 'Invariant', expression, ...(label !== null ? {label} : {}) }));
          break;
        }
        default: this.expected('stateメンバー');
      }
    }
    this.expect('}');
    return this.span(start, { kind: 'StateDeclaration', name: name.value, members });
  }

  parseTimer() {
    const start = this.expect('timer'); const name = this.expectIdentifier(); this.expect(';');
    return this.span(start, { kind: 'TimerDeclaration', name: name.value });
  }

  parseTransition() {
    const start = this.expect('transition'); const name = this.expectIdentifier();
    this.expect('from'); const source = this.parseSource(); this.expect('on'); const trigger = this.parseTrigger();
    let transitionKind; let target = null;
    if (this.match('external')) { transitionKind = 'external'; this.expect('to'); target = this.parsePath(); }
    else if (this.match('internal')) transitionKind = 'internal';
    else this.expected('"external" または "internal"');
    this.expect('priority'); const priority = this.expectIdentifier();
    this.expect('{'); let guard = null; let action = null;
    if (this.match('guard')) { guard = this.parseExpression(); this.expect(';'); }
    if (this.match('action')) action = this.parseBlock();
    this.expect('}');
    return this.span(start, { kind: 'TransitionDeclaration', name: name.value, source, trigger, transitionKind, target, priority: priority.value, guard, action });
  }

  parseSource() {
    if (this.match('*')) return Object.freeze({ kind: 'GlobalWildcardSource' });
    const path = this.parsePath();
    if (this.at('.') && this.current(1).value === '*') { this.take(); this.take(); return Object.freeze({ kind: 'DescendantWildcardSource', path }); }
    return Object.freeze({ kind: 'StateSource', path });
  }

  parseTrigger() {
    if (this.match('auto')) return Object.freeze({ kind: 'AutoTrigger' });
    if (this.match('timeout')) { this.expect('('); const timer = this.parsePath(); this.expect(')'); return Object.freeze({ kind: 'TimeoutTrigger', timer }); }
    const event = this.expectIdentifier(); return Object.freeze({ kind: 'EventTrigger', event: event.value, span: { start: event.start, end: event.end } });
  }

  parsePath() {
    const parts = [this.expectIdentifier().value];
    while (this.at('.') && this.current(1).kind === 'word') { this.take(); parts.push(this.take().value); }
    return Object.freeze(parts);
  }

  parseBlock() {
    const start = this.expect('{'); const statements = [];
    while (!this.at('}')) {
      if (this.at('start')) statements.push(this.parseTimerStart());
      else if (this.at('cancel')) statements.push(this.parseTimerCancel());
      else statements.push(this.parseAssignment());
    }
    this.expect('}'); return this.span(start, { kind: 'Block', statements });
  }

  parseTimerStart() {
    const start = this.expect('start'); const timer = this.parsePath(); this.expect('for'); const duration = this.parseExpression(); this.expect(';');
    return this.span(start, { kind: 'TimerStartStatement', timer, duration });
  }

  parseTimerCancel() {
    const start = this.expect('cancel'); const timer = this.parsePath(); this.expect(';');
    return this.span(start, { kind: 'TimerCancelStatement', timer });
  }

  parseAssignment() {
    const start = this.expectIdentifier(); this.expect('='); const expression = this.parseExpression(); this.expect(';');
    return this.span(start, { kind: 'AssignmentStatement', target: start.value, expression });
  }

  parseExpression() { return this.withDepth(() => this.parseBinaryLevel(() => this.parseXor(), ['OR'], false)); }
  parseXor() { return this.parseBinaryLevel(() => this.parseAnd(), ['XOR'], false); }
  parseAnd() { return this.parseBinaryLevel(() => this.parseEquality(), ['AND'], false); }
  parseEquality() { return this.parseBinaryLevel(() => this.parseRelation(), ['==', '!='], true); }
  parseRelation() { return this.parseBinaryLevel(() => this.parseSum(), ['<', '<=', '>', '>='], true); }
  parseSum() { return this.parseBinaryLevel(() => this.parseProduct(), ['+', '-'], false); }
  parseProduct() { return this.parseBinaryLevel(() => this.parseUnary(), ['*', '/', '%'], false); }

  expression(node, children = []) {
    const depth = 1 + children.reduce((max, c) => Math.max(max, this.expressionDepths.get(c) || 1), 0);
    if (depth > 512) fail("RESOURCE_AST_DEPTH", "resource", "式ASTが安全に解析できる深さ512を超えています。", node.span.start, node.span.end);
    this.expressionDepths.set(node, depth); return node;
  }

  parseBinaryLevel(next, operators, single) {
    let left = next(); let count = 0;
    while (operators.includes(this.current().value)) {
      if (single && count > 0) fail('PARSE_UNEXPECTED_TOKEN', 'parse', '比較演算子を連鎖できません。', this.current().start, this.current().end);
      const operator = this.take(); const right = next();
      left = this.expression(Object.freeze({ kind: 'BinaryExpression', operator: operator.value, left, right, span: { start: left.span.start, end: right.span.end } }), [left, right]);
      count += 1;
    }
    return left;
  }

  parseUnary() { return this.withDepth(() => this.parseUnaryBody()); }
  parseUnaryBody() {
    if (['NOT', '+', '-'].includes(this.current().value)) {
      const operator = this.take(); const operand = this.parseUnary();
      return this.expression(Object.freeze({ kind: 'UnaryExpression', operator: operator.value, operand, span: { start: operator.start, end: operand.span.end } }), [operand]);
    }
    return this.parsePrimary();
  }

  parsePrimary() {
    const token = this.current();
    if (this.match('(')) { const expression = this.parseExpression(); this.expect(')'); const node = Object.freeze({ ...expression, span: { start: token.start, end: this.current(-1).end } }); this.expressionDepths.set(node, this.expressionDepths.get(expression) || 1); return node; }
    if (token.kind === 'int' || token.kind === 'real' || token.kind === 'duration' || token.kind === 'string' || token.value === 'true' || token.value === 'false') {
      this.take(); return Object.freeze({ kind: 'Literal', literalType: token.kind === 'word' ? 'bool' : token.kind, value: token.value, span: { start: token.start, end: token.end } });
    }
    if (token.kind === 'word') {
      this.take();
      if (this.match('(')) {
        const args = [];
        if (!this.at(')')) { do { args.push(this.parseExpression()); } while (this.match(',')); }
        this.expect(')');
        return this.expression(Object.freeze({ kind: 'CallExpression', callee: token.value, builtin: BUILTINS.has(token.value), args, span: { start: token.start, end: this.current(-1).end } }), args);
      }
      const parts = [token.value];
      while (this.match('.')) parts.push(this.expectIdentifier().value);
      return Object.freeze({ kind: parts.length === 1 ? 'NameExpression' : 'QualifiedNameExpression', parts, span: { start: token.start, end: this.current(-1).end } });
    }
    this.expected('式');
  }
}

function parse(source) { return new Parser(source).parseDocument(); }

module.exports = { Parser, parse, PARSER_DEPTH_LIMIT };
},
"./replay.cjs":function(module,exports,require){
'use strict';

const { Journal } = require('./journal.cjs');
const { dtoToSnapshot } = require('./session.cjs');
const { V53Engine } = require('./engine.cjs');

class ReplayError extends Error {
  constructor(code, message, operationIndex = -1) { super(message); this.name = 'ReplayError'; this.code = code; this.operationIndex = operationIndex; }
}

function replayJournal(compilation, value) {
  const engine = replayEngine(compilation, value);
  return Object.freeze({ ok: true, operations: engine.getJournalLength(), snapshot: engine.getSnapshot(), journal: engine.getJournal() });
}

function replayEngine(compilation, value) {
  if (!compilation?.ok) throw new ReplayError('REPLAY_MODEL_INVALID', '成功したコンパイル結果が必要です。');
  const journal = Journal.validate(value);
  validateHeader(compilation, journal.header);
  const engine = new V53Engine(compilation);
  for (const expected of journal.entries) {
    const result = executeOperation(engine, expected.operation, expected.operationIndex);
    const actual = engine.getJournalEntry(expected.operationIndex);
    const resultClass = result.ok ? 'success' : result.rejected ? 'rejection' : 'failure';
    if (resultClass !== expected.resultClass || (result.ok ? '' : result.code) !== expected.diagnosticCode) throw new ReplayError('REPLAY_RESULT_MISMATCH', `操作${expected.operationIndex}の結果が一致しません。`, expected.operationIndex);
    if (!actual) throw new ReplayError('REPLAY_DIGEST_MISMATCH', '再実行結果のJournal Entryがありません。', expected.operationIndex);
    for (const field of ['beforeDigest', 'afterDigest', 'previousEntryDigest', 'entryDigest']) {
      if (actual[field] !== expected[field]) throw new ReplayError('REPLAY_DIGEST_MISMATCH', `操作${expected.operationIndex}の${field}が一致しません。`, expected.operationIndex);
    }
  }
  return engine;
}

function validateHeader(compilation, header) {
  const ir = compilation.ir;
  if (header.modelDigest !== compilation.modelDigest) throw new ReplayError('REPLAY_MODEL_MISMATCH', 'JournalのmodelDigestが一致しません。');
  for (const field of ['languageVersion', 'semanticsVersion', 'numericProfile']) if (header[field] !== ir[field]) throw new ReplayError('REPLAY_CONFIGURATION_MISMATCH', `Journalの${field}が一致しません。`);
  if (Object.keys(ir.limits).some(key => header.limits[key] !== ir.limits[key])) throw new ReplayError('REPLAY_CONFIGURATION_MISMATCH', 'Journalのlimitsが一致しません。');
}

function executeOperation(engine, operation, index) {
  if (operation.kind === 'start') return engine.start(operation.inputs || {});
  if (operation.kind === 'dispatch') return engine.dispatch(operation.event, operation.arguments || {}, operation.inputs);
  if (operation.kind === 'setInputs') return engine.setInputs(operation.inputs || {});
  if (operation.kind === 'advance') return engine.advance(operation.duration);
  if (operation.kind === 'undo') return engine.undo();
  if (operation.kind === 'redo') return engine.redo();
  if (operation.kind === 'restore' && operation.snapshot) return engine.restore(dtoToSnapshot(operation.snapshot));
  throw new ReplayError('REPLAY_OPERATION_UNSUPPORTED', `再実行できない操作です: ${operation.kind}`, index);
}

module.exports = { ReplayError, replayJournal, replayEngine, validateHeader, executeOperation };

},
"./resources.cjs":function(module,exports,require){
'use strict';

const LIMITS = Object.freeze({
  modelBytes: 5 * 1024 * 1024,
  states: 10000,
  transitions: 50000,
  values: 10000,
  hierarchyDepth: 64,
  expressionDepth: 128,
  expressionNodes: 1000,
  microsteps: 1000,
  evaluations: 100000,
  canonicalBytes: 50 * 1024 * 1024,
});

function checkResources(ast, sourceBytes, limits = LIMITS) {
  const diagnostics = [];
  const report = (code, message, node = ast.model) => diagnostics.push({
    code, severity: 'error', phase: 'resource', message, file: node.file || '<memory>',
    startOffset: node.span?.start || 0, endOffset: node.span?.end || 0,
  });
  if (sourceBytes > limits.modelBytes) report('RESOURCE_MODEL_BYTES', `モデル入力${sourceBytes}バイトが上限${limits.modelBytes}を超えています。`);

  let stateCount = 0; let transitionCount = 0; let valueCount = 0; let maxHierarchy = 0;
  const expressions = [];
  const visitState = (state, depth) => {
    stateCount += 1; maxHierarchy = Math.max(maxHierarchy, depth);
    for (const member of state.members) {
      if (member.kind === 'StateDeclaration') visitState(member, depth + 1);
      else if (member.kind === 'Invariant') expressions.push(member.expression);
      else if (member.kind === 'Lifecycle') for (const statement of member.body.statements) collectStatement(statement);
    }
  };
  const collectStatement = (statement) => {
    if (statement.expression) expressions.push(statement.expression);
    if (statement.duration) expressions.push(statement.duration);
  };
  for (const declaration of ast.model.declarations) {
    if (declaration.kind === 'StateDeclaration') visitState(declaration, 1);
    else if (declaration.kind === 'TransitionDeclaration') {
      transitionCount += 1;
      if (declaration.guard) expressions.push(declaration.guard);
      if (declaration.action) for (const statement of declaration.action.statements) collectStatement(statement);
    } else if (declaration.kind === 'ValueDeclaration') { valueCount += 1; expressions.push(declaration.initializer); }
  }
  if (stateCount > limits.states) report('RESOURCE_STATE_COUNT', `状態数${stateCount}が上限${limits.states}を超えています。`);
  if (transitionCount > limits.transitions) report('RESOURCE_TRANSITION_COUNT', `遷移数${transitionCount}が上限${limits.transitions}を超えています。`);
  if (valueCount > limits.values) report('RESOURCE_VALUE_COUNT', `値宣言数${valueCount}が上限${limits.values}を超えています。`);
  if (maxHierarchy > limits.hierarchyDepth) report('RESOURCE_HIERARCHY_DEPTH', `階層深さ${maxHierarchy}が上限${limits.hierarchyDepth}を超えています。`);

  for (const expression of expressions) {
    const metric = expressionMetric(expression);
    if (metric.depth > limits.expressionDepth) report('RESOURCE_AST_DEPTH', `式AST深さ${metric.depth}が上限${limits.expressionDepth}を超えています。`, expression);
    if (metric.nodes > limits.expressionNodes) report('RESOURCE_AST_NODES', `式ASTノード数${metric.nodes}が上限${limits.expressionNodes}を超えています。`, expression);
  }
  return Object.freeze(diagnostics.map(Object.freeze));
}

function expressionMetric(expression) {
  if (!expression || typeof expression !== 'object') return { nodes: 0, depth: 0 };
  let children = [];
  if (expression.kind === 'UnaryExpression') children = [expression.operand];
  else if (expression.kind === 'BinaryExpression') children = [expression.left, expression.right];
  else if (expression.kind === 'CallExpression') children = expression.args;
  if (children.length === 0) return { nodes: 1, depth: 1 };
  const metrics = children.map(expressionMetric);
  return { nodes: 1 + metrics.reduce((sum, item) => sum + item.nodes, 0), depth: 1 + Math.max(...metrics.map((item) => item.depth)) };
}

module.exports = { LIMITS, checkResources, expressionMetric };

},
"./runtime.cjs":function(module,exports,require){
'use strict';

const { evaluateExpression, ConstantEvaluationError } = require('./constants.cjs');

class RuntimeError extends Error {
  constructor(code, message, node, cause) { super(message); this.name = 'RuntimeError'; this.code = code; this.node = node; this.cause = cause; }
}

function evaluate(node, runtime, parameters = new Map(), budget = null) {
  try {
    return evaluateExpression(node, (name) => {
      if (parameters.has(name)) return parameters.get(name);
      if (runtime.variables.has(name)) return runtime.variables.get(name);
      if (runtime.inputs.has(name)) return runtime.inputs.get(name);
      if (runtime.constants.has(name)) return runtime.constants.get(name);
      throw new RuntimeError('NAME_UNDEFINED', `${name}は実行環境にありません。`, node);
    }, budget);
  } catch (error) {
    if (error instanceof RuntimeError) throw error;
    if (error instanceof ConstantEvaluationError) throw new RuntimeError(error.code, error.message, error.node || node, error);
    throw new RuntimeError('ENGINE_INTERNAL', error.message, node, error);
  }
}

function executeBlock(block, runtime, parameters = new Map(), budget = null) {
  if (!block) return;
  for (const statement of block.statements) {
    if (statement.kind === 'AssignmentStatement') {
      runtime.variables.set(statement.target, evaluate(statement.expression, runtime, parameters, budget));
    } else if (statement.kind === 'TimerStartStatement') {
      const duration = evaluate(statement.duration, runtime, parameters, budget);
      const name = statement.timer.join('.');
      const deadline = runtime.logicalTime + duration.value;
      if (!Number.isSafeInteger(deadline)) throw new RuntimeError('EVAL_OVERFLOW', 'タイマー満了時刻が範囲外です。', statement);
      runtime.timers.set(name, { running: true, deadline });
    } else if (statement.kind === 'TimerCancelStatement') {
      runtime.timers.set(statement.timer.join('.'), { running: false, deadline: 0 });
    } else {
      throw new RuntimeError('ENGINE_INTERNAL', `未知の文${statement.kind}です。`, statement);
    }
  }
}

module.exports = { RuntimeError, evaluate, executeBlock };

},
"./semantic.cjs":function(module,exports,require){
'use strict';

const RESERVED = new Set([
  'language', 'dpp', 'import', 'model', 'enum', 'input', 'var', 'const', 'event',
  'initial', 'state', 'timer', 'entry', 'exit', 'invariant', 'transition', 'from',
  'on', 'external', 'to', 'internal', 'priority', 'guard', 'action', 'start',
  'for', 'cancel', 'timeout', 'auto', 'interrupt', 'high', 'normal', 'low',
  'bool', 'int', 'real', 'string', 'duration', 'true', 'false', 'PI', 'NOT',
  'AND', 'OR', 'XOR', 'to_real', 'abs', 'min', 'max', 'floor', 'ceil', 'round',
  'sqrt', 'pow', 'sin', 'cos', 'tan',
]);

const BUILTIN_TYPES = new Set(['bool', 'int', 'real', 'string', 'duration']);
const PRIORITIES = new Set(['interrupt', 'high', 'normal', 'low']);
const NUMERIC = new Set(['int', 'real']);
const UNIT_SCALE = Object.freeze({ us: 1, ms: 1000, s: 1000000, min: 60000000 });

function location(node) {
  const span = node?.span || { start: 0, end: 0 };
  return { file: node?.file || '<memory>', startOffset: span.start, endOffset: span.end };
}

function analyze(ast) {
  const diagnostics = [];
  const types = new Map([...BUILTIN_TYPES].map((name) => [name, { kind: 'builtin', name }]));
  const values = new Map();
  const events = new Map();
  const states = new Map();
  const timers = new Map();
  const transitions = new Map();
  const enumMembers = new Map();

  const report = (code, phase, message, node, extra = {}) => {
    diagnostics.push({ code, severity: 'error', phase, message, ...location(node), ...extra });
  };
  const declare = (map, name, symbol, node) => {
    if (RESERVED.has(name)) report('NAME_RESERVED', 'name', `予約名 ${name} は宣言できません。`, node);
    if (map.has(name)) {
      const prior = map.get(name);
      report('NAME_DUPLICATE', 'name', `${name} は重複しています。`, node, { relatedLocations: [location(prior.node)] });
      return false;
    }
    map.set(name, { ...symbol, name, node });
    return true;
  };

  for (const declaration of ast.model.declarations) {
    if (declaration.kind === 'EnumDeclaration') {
      if (declare(types, declaration.name, { kind: 'enum' }, declaration)) {
        const members = new Map();
        for (const member of declaration.members) {
          if (members.has(member)) report('NAME_DUPLICATE', 'name', `${declaration.name}.${member} は重複しています。`, declaration);
          else members.set(member, true);
        }
        enumMembers.set(declaration.name, members);
      }
    } else if (declaration.kind === 'ValueDeclaration') {
      declare(values, declaration.name, { kind: 'value', storage: declaration.storage, valueTypeNode: declaration.valueType }, declaration);
    } else if (declaration.kind === 'EventDeclaration') {
      declare(events, declaration.name, { kind: 'event', declaration }, declaration);
    } else if (declaration.kind === 'StateDeclaration') {
      collectState(declaration, '', null);
    } else if (declaration.kind === 'TransitionDeclaration') {
      declare(transitions, declaration.name, { kind: 'transition', declaration }, declaration);
    }
  }

  function collectState(state, parentPath, parent) {
    const path = parentPath ? `${parentPath}.${state.name}` : state.name;
    if (!declare(states, path, { kind: 'state', declaration: state, parent, path, localName: state.name }, state)) return;
    const symbol = states.get(path);
    symbol.children = [];
    symbol.initials = [];
    symbol.lifecycle = new Map();
    if (parent) parent.children.push(symbol);
    for (const member of state.members) {
      if (member.kind === 'StateDeclaration') collectState(member, path, symbol);
      else if (member.kind === 'TimerDeclaration') {
        const timerPath = `${path}.${member.name}`;
        declare(timers, timerPath, { kind: 'timer', owner: symbol, path: timerPath }, member);
      } else if (member.kind === 'InitialDeclaration') symbol.initials.push(member);
      else if (member.kind === 'Lifecycle' || member.kind === 'Invariant') {
        const key = member.kind === 'Lifecycle' ? member.lifecycle : 'invariant';
        if (symbol.lifecycle.has(key)) report('NAME_DUPLICATE', 'model', `${path} の ${key} は複数宣言できません。`, member, { relatedLocations: [location(symbol.lifecycle.get(key))] });
        else symbol.lifecycle.set(key, member);
      }
    }
  }

  const resolveType = (typeNode) => {
    const symbol = types.get(typeNode.name);
    if (!symbol) { report('NAME_UNDEFINED', 'name', `型 ${typeNode.name} は宣言されていません。`, typeNode); return '<error>'; }
    return symbol.name;
  };

  for (const symbol of values.values()) symbol.valueType = resolveType(symbol.valueTypeNode);
  for (const symbol of events.values()) {
    const names = new Map();
    symbol.parameters = new Map();
    for (const parameter of symbol.declaration.parameters) {
      if (RESERVED.has(parameter.name) || values.has(parameter.name)) report('NAME_SHADOWING', 'name', `イベント引数 ${parameter.name} は予約名またはモデル値を隠します。`, parameter);
      if (names.has(parameter.name)) report('NAME_DUPLICATE', 'name', `イベント引数 ${parameter.name} は重複しています。`, parameter, { relatedLocations: [location(names.get(parameter.name))] });
      else {
        names.set(parameter.name, parameter);
        symbol.parameters.set(parameter.name, { name: parameter.name, valueType: resolveType(parameter.valueType), node: parameter });
      }
    }
  }

  validateInitials();
  validateValues();
  validateStates();
  validateTransitions();
  detectConstCycles();

  diagnostics.sort((a, b) => a.startOffset - b.startOffset || a.endOffset - b.endOffset || a.code.localeCompare(b.code, 'en'));
  return Object.freeze({
    ok: diagnostics.length === 0,
    diagnostics: Object.freeze(diagnostics.map(Object.freeze)),
    model: ast.model,
    symbols: Object.freeze({ types, values, events, states, timers, transitions }),
  });

  function validateInitials() {
    const topStates = [...states.values()].filter((state) => state.parent === null);
    const modelInitials = ast.model.declarations.filter((item) => item.kind === 'InitialDeclaration');
    if (modelInitials.length === 0) report('MODEL_INITIAL_MISSING', 'model', 'modelのinitialが必要です。', ast.model);
    if (modelInitials.length > 1) for (const duplicate of modelInitials.slice(1)) report('NAME_DUPLICATE', 'model', 'modelのinitialは一つだけです。', duplicate, { relatedLocations: [location(modelInitials[0])] });
    if (modelInitials[0] && !topStates.some((state) => state.localName === modelInitials[0].target)) report('MODEL_INITIAL_NOT_CHILD', 'model', `model initial ${modelInitials[0].target} はトップレベル状態ではありません。`, modelInitials[0]);

    for (const state of states.values()) {
      if (state.children.length > 0 && state.initials.length === 0) report('MODEL_INITIAL_MISSING', 'model', `${state.path} にはinitialが必要です。`, state.declaration);
      if (state.children.length === 0 && state.initials.length > 0) for (const initial of state.initials) report('MODEL_INITIAL_ON_LEAF', 'model', `葉状態 ${state.path} にinitialは指定できません。`, initial);
      if (state.initials.length > 1) for (const duplicate of state.initials.slice(1)) report('NAME_DUPLICATE', 'model', `${state.path} のinitialは一つだけです。`, duplicate, { relatedLocations: [location(state.initials[0])] });
      if (state.children.length > 0 && state.initials[0] && !state.children.some((child) => child.localName === state.initials[0].target)) report('MODEL_INITIAL_NOT_CHILD', 'model', `${state.initials[0].target} は ${state.path} の直接の子ではありません。`, state.initials[0]);
    }
  }

  function validateValues() {
    for (const symbol of values.values()) {
      const context = { parameters: new Map(), constOnly: symbol.storage === 'const', constRefs: new Set() };
      const actual = infer(symbol.node.initializer, context);
      if (actual !== '<error>' && symbol.storage !== 'const' && !isInitializer(symbol.node.initializer)) report('TYPE_NOT_ASSIGNABLE', 'type', `${symbol.storage}の初期値は同型リテラルに限ります。`, symbol.node.initializer);
      requireSame(symbol.valueType, actual, symbol.node.initializer, `${symbol.name}の初期値`);
      symbol.constRefs = context.constRefs;
    }
  }

  function isInitializer(expression) {
    if (expression.kind === 'Literal' || expression.kind === 'QualifiedNameExpression') return true;
    return expression.kind === 'UnaryExpression' && ['+', '-'].includes(expression.operator) && expression.operand.kind === 'Literal' && ['int', 'real'].includes(expression.operand.literalType);
  }

  function validateStates() {
    for (const state of states.values()) {
      for (const member of state.lifecycle.values()) {
        if (member.kind === 'Invariant') {
          const type = infer(member.expression, emptyContext());
          if (type !== '<error>' && type !== 'bool') report('TYPE_NOT_BOOLEAN', 'type', `${state.path}のInvariantはboolでなければなりません。`, member.expression, { actualType: type });
        } else validateBlock(member.body, emptyContext(), state);
      }
    }
  }

  function validateTransitions() {
    for (const symbol of transitions.values()) {
      const transition = symbol.declaration;
      const activeBase = resolveSource(transition.source, transition);
      let parameters = new Map();
      if (transition.trigger.kind === 'EventTrigger') {
        const event = events.get(transition.trigger.event);
        if (!event) report('NAME_UNDEFINED', 'name', `イベント ${transition.trigger.event} は宣言されていません。`, transition);
        else parameters = event.parameters;
      } else if (transition.trigger.kind === 'TimeoutTrigger') {
        const timerPath = transition.trigger.timer.join('.');
        const timer = timers.get(timerPath);
        if (!timer) report('NAME_UNDEFINED', 'name', `タイマー ${timerPath} は宣言されていません。`, transition);
        else if (activeBase && !ownerCanBeActive(timer.owner.path, activeBase)) report('MODEL_TIMER_OWNER', 'model', `${timerPath}の所有状態はSourceで有効になりません。`, transition);
      }
      if (!PRIORITIES.has(transition.priority)) report('PARSE_UNEXPECTED_TOKEN', 'model', `Priority ${transition.priority} は無効です。`, transition);
      if (transition.transitionKind === 'external' && !states.has(transition.target.join('.'))) report('MODEL_TARGET_INVALID', 'model', `Target ${transition.target.join('.')} は存在しません。`, transition);
      const context = { parameters, constOnly: false, constRefs: new Set() };
      if (transition.guard) {
        const type = infer(transition.guard, context);
        if (type !== '<error>' && type !== 'bool') report('TYPE_NOT_BOOLEAN', 'type', 'Guardはboolでなければなりません。', transition.guard, { actualType: type });
      }
      if (transition.action) validateBlock(transition.action, context, activeBase ? states.get(activeBase) : null, activeBase);
    }
  }

  function resolveSource(source, node) {
    if (source.kind === 'GlobalWildcardSource') return null;
    const path = source.path.join('.');
    if (!states.has(path)) { report('MODEL_SOURCE_INVALID', 'model', `Source ${path} は存在しません。`, node); return null; }
    return path;
  }

  function ownerCanBeActive(owner, activeBase) { return activeBase === owner || activeBase.startsWith(`${owner}.`); }

  function validateBlock(block, context, state, activeBase = state?.path || null) {
    for (const statement of block.statements) {
      if (statement.kind === 'AssignmentStatement') {
        const target = values.get(statement.target);
        if (!target) report('NAME_UNDEFINED', 'name', `代入先 ${statement.target} は宣言されていません。`, statement);
        else if (target.storage !== 'var') report('TYPE_NOT_ASSIGNABLE', 'type', `${target.storage} ${statement.target} は代入できません。`, statement);
        const actual = infer(statement.expression, context);
        if (target) requireSame(target.valueType, actual, statement.expression, `${statement.target}への代入`);
      } else {
        const timerPath = statement.timer.join('.');
        const timer = timers.get(timerPath);
        if (!timer) report('NAME_UNDEFINED', 'name', `タイマー ${timerPath} は宣言されていません。`, statement);
        else if (!activeBase || !ownerCanBeActive(timer.owner.path, activeBase)) report('MODEL_TIMER_OWNER', 'model', `${timerPath}の所有状態はこの処理で有効とは限りません。`, statement);
        if (statement.kind === 'TimerStartStatement') requireSame('duration', infer(statement.duration, context), statement.duration, 'タイマー時間');
      }
    }
  }

  function emptyContext() { return { parameters: new Map(), constOnly: false, constRefs: new Set() }; }

  function requireSame(expected, actual, node, subject) {
    if (expected !== '<error>' && actual !== '<error>' && expected !== actual) report('TYPE_MISMATCH', 'type', `${subject}は${expected}が必要ですが${actual}です。`, node, { expectedType: expected, actualType: actual });
  }

  function infer(expression, context) {
    switch (expression.kind) {
      case 'Literal': return literalType(expression);
      case 'NameExpression': return nameType(expression.parts[0], expression, context);
      case 'QualifiedNameExpression': return qualifiedType(expression);
      case 'UnaryExpression': return unaryType(expression, context);
      case 'BinaryExpression': return binaryType(expression, context);
      case 'CallExpression': return callType(expression, context);
      default: report('TYPE_MISMATCH', 'type', `未知の式 ${expression.kind} です。`, expression); return '<error>';
    }
  }

  function literalType(expression) {
    if (expression.literalType === 'int') {
      const value = Number(expression.value);
      if (!Number.isSafeInteger(value)) report('EVAL_OVERFLOW', 'type', 'intリテラルが範囲外です。', expression);
    } else if (expression.literalType === 'real') {
      if (!Number.isFinite(Number(expression.value))) report('EVAL_NON_FINITE', 'type', 'realリテラルが有限値ではありません。', expression);
    } else if (expression.literalType === 'duration') {
      const match = /^(\d+)(us|ms|s|min)$/.exec(expression.value);
      const value = match ? Number(match[1]) * UNIT_SCALE[match[2]] : NaN;
      if (!Number.isSafeInteger(value)) report('EVAL_OVERFLOW', 'type', 'durationリテラルが範囲外です。', expression);
    }
    return expression.literalType;
  }

  function nameType(name, node, context) {
    if (name === 'PI') return 'real';
    if (context.parameters.has(name)) return context.parameters.get(name).valueType;
    const symbol = values.get(name);
    if (!symbol) { report('NAME_UNDEFINED', 'name', `${name} は宣言されていません。`, node); return '<error>'; }
    if (context.constOnly && symbol.storage !== 'const') report('TYPE_NOT_ASSIGNABLE', 'type', `const式から${symbol.storage} ${name}を参照できません。`, node);
    if (context.constOnly && symbol.storage === 'const') context.constRefs.add(name);
    return symbol.valueType;
  }

  function qualifiedType(expression) {
    if (expression.parts.length !== 2) { report('NAME_WRONG_NAMESPACE', 'name', `${expression.parts.join('.')} は値式として参照できません。`, expression); return '<error>'; }
    const [typeName, member] = expression.parts;
    const type = types.get(typeName);
    if (!type || type.kind !== 'enum' || !enumMembers.get(typeName)?.has(member)) {
      report('NAME_UNDEFINED', 'name', `enum値 ${typeName}.${member} は宣言されていません。`, expression); return '<error>';
    }
    return typeName;
  }

  function unaryType(expression, context) {
    const operand = infer(expression.operand, context);
    if (expression.operator === 'NOT') {
      if (operand !== '<error>' && operand !== 'bool') report('TYPE_OPERATOR_UNSUPPORTED', 'type', 'NOTはboolだけに使用できます。', expression);
      return operand === '<error>' ? '<error>' : 'bool';
    }
    if (!NUMERIC.has(operand) && operand !== '<error>') report('TYPE_OPERATOR_UNSUPPORTED', 'type', `${expression.operator}はintまたはrealだけに使用できます。`, expression);
    return NUMERIC.has(operand) ? operand : '<error>';
  }

  function binaryType(expression, context) {
    const left = infer(expression.left, context);
    const right = infer(expression.right, context);
    if (left === '<error>' || right === '<error>') return '<error>';
    if (left !== right) { report('TYPE_OPERATOR_UNSUPPORTED', 'type', `${expression.operator}で${left}と${right}を混在できません。`, expression); return '<error>'; }
    const op = expression.operator;
    if (['AND', 'OR', 'XOR'].includes(op)) return requireOperatorType(expression, left === 'bool', 'bool');
    if (['==', '!='].includes(op)) return 'bool';
    if (['<', '<=', '>', '>='].includes(op)) return requireOperatorType(expression, ['int', 'real', 'duration'].includes(left), 'bool');
    if (['+', '-'].includes(op)) return requireOperatorType(expression, ['int', 'real', 'duration'].includes(left), left);
    if (op === '*') return requireOperatorType(expression, NUMERIC.has(left), left);
    if (op === '/') return requireOperatorType(expression, left === 'real', 'real');
    if (op === '%') return requireOperatorType(expression, left === 'int', 'int');
    report('TYPE_OPERATOR_UNSUPPORTED', 'type', `演算子 ${op} は未対応です。`, expression); return '<error>';
  }

  function requireOperatorType(expression, condition, result) {
    if (!condition) { report('TYPE_OPERATOR_UNSUPPORTED', 'type', `${expression.operator}をこの型へ使用できません。`, expression); return '<error>'; }
    return result;
  }

  function callType(expression, context) {
    const args = expression.args.map((arg) => infer(arg, context));
    const signatures = {
      to_real: [['int'], 'real'], abs: [['numeric'], 'same'], min: [['sameNumeric', 'sameNumeric'], 'same'], max: [['sameNumeric', 'sameNumeric'], 'same'],
      floor: [['real'], 'int'], ceil: [['real'], 'int'], round: [['real'], 'int'], sqrt: [['real'], 'real'], pow: [['real', 'real'], 'real'],
      sin: [['real'], 'real'], cos: [['real'], 'real'], tan: [['real'], 'real'],
    };
    const signature = signatures[expression.callee];
    if (!signature) { report('CALL_UNKNOWN', 'type', `関数 ${expression.callee} は許可されていません。`, expression); return '<error>'; }
    if (args.length !== signature[0].length) { report('CALL_ARITY', 'type', `${expression.callee}の引数数が違います。`, expression); return '<error>'; }
    let valid = true;
    for (let i = 0; i < args.length; i += 1) {
      const expected = signature[0][i];
      const okay = expected === args[i] || (expected === 'numeric' && NUMERIC.has(args[i])) || (expected === 'sameNumeric' && NUMERIC.has(args[i]) && args.every((item) => item === args[0]));
      if (!okay && args[i] !== '<error>') { report('CALL_ARGUMENT_TYPE', 'type', `${expression.callee}の引数${i + 1}の型が不正です。`, expression.args[i], { actualType: args[i] }); valid = false; }
    }
    if (!valid || args.includes('<error>')) return '<error>';
    return signature[1] === 'same' ? args[0] : signature[1];
  }

  function detectConstCycles() {
    const visiting = new Set(); const visited = new Set();
    const visit = (name, chain) => {
      if (visiting.has(name)) { report('NAME_CONST_CYCLE', 'name', `const依存が循環しています: ${[...chain, name].join(' -> ')}`, values.get(name).node); return; }
      if (visited.has(name)) return;
      visiting.add(name);
      for (const dependency of values.get(name)?.constRefs || []) visit(dependency, [...chain, name]);
      visiting.delete(name); visited.add(name);
    };
    for (const [name, symbol] of values) if (symbol.storage === 'const') visit(name, []);
  }
}

module.exports = { analyze, RESERVED };

},
"./session.cjs":function(module,exports,require){
'use strict';

const { encode, hexDigest, record, sequence, semanticStateDigest } = require('./canonical.cjs');
const { canonicalValue, Journal } = require('./journal.cjs');
const { closed, canonicalSnapshotDto } = require('./wire.cjs');
const { VERSIONS } = require('./versions.cjs');
const { parseJsonUnique } = require('./json.cjs');

class SessionError extends Error {
  constructor(code, message) { super(message); this.name = 'SessionError'; this.code = code; }
}

function exportSession(modelDigest, snapshot, journal) {
  const journalDto = journal instanceof Journal ? journal.export() : Journal.validate(journal);
  validateRelationship(modelDigest, snapshot, journalDto);
  const body = {
    formatVersion: VERSIONS.session, modelDigest,
    snapshot: snapshotToDto(snapshot),
    journal: journalDto,
  };
  return JSON.stringify({ ...body, sessionDigest: digestSession(body) }, null, 2);
}

function importSession(text, expectedModelDigest) {
  let value;
  try { value = parseJsonUnique(text); } catch { throw new SessionError('SESSION_JSON', 'Session JSONを解析できません。'); }
  if (value?.formatVersion !== VERSIONS.session) throw new SessionError('SESSION_FORMAT', 'Session形式が不正です。');
  if (value.modelDigest !== expectedModelDigest) throw new SessionError('SESSION_MODEL_MISMATCH', 'SessionのmodelDigestが一致しません。');
  const { sessionDigest, ...body } = value;
  if (sessionDigest !== digestSession(body)) throw new SessionError('SESSION_DIGEST', 'Sessionのdigestが一致しません。');
  const journal = Journal.validate(value.journal);
  const snapshot = dtoToSnapshot(value.snapshot);
  validateRelationship(value.modelDigest, snapshot, journal);
  return { snapshot, journal };
}

function snapshotToDto(snapshot) {
  if (!snapshot) throw new SessionError('SESSION_SNAPSHOT', 'Snapshotがありません。');
  return {
    snapshotVersion: snapshot.snapshotVersion, modelDigest: snapshot.modelDigest, leafState: snapshot.leafState,
    inputs: [...snapshot.inputs], variables: [...snapshot.variables], constants: [...snapshot.constants],
    logicalTime: snapshot.logicalTime, timers: [...snapshot.timers], macrostepCount: snapshot.macrostepCount,
    stateCoverage: [...snapshot.stateCoverage], transitionCoverage: [...snapshot.transitionCoverage],
    historyCursor: snapshot.historyCursor, snapshotDigest: snapshot.snapshotDigest,
  };
}

function dtoToSnapshot(dto) {
  try {
    encode(canonicalSnapshotDto(dto));
    return {
      snapshotVersion: dto.snapshotVersion, modelDigest: dto.modelDigest, leafState: dto.leafState,
      inputs: new Map(dto.inputs), variables: new Map(dto.variables), constants: new Map(dto.constants),
      logicalTime: dto.logicalTime, timers: new Map(dto.timers), macrostepCount: dto.macrostepCount,
      stateCoverage: new Set(dto.stateCoverage), transitionCoverage: new Set(dto.transitionCoverage),
      historyCursor: dto.historyCursor, snapshotDigest: dto.snapshotDigest,
    };
  } catch { throw new SessionError('SESSION_SNAPSHOT', 'Snapshot DTOが不正です。'); }
}

function digestSession(body) {
  try {
    closed(body, ['formatVersion', 'modelDigest', 'snapshot', 'journal']);
    // Hash payloads, not only their supplied digests. Header is covered as well.
    const journal = Journal.validate(body.journal), h = journal.header;
    const header = record('V53.JournalHeader.2', [h.formatVersion, h.languageVersion, h.semanticsVersion, h.numericProfile,
      record('Limits', Object.keys(require('./resources.cjs').LIMITS).map(key => h.limits[key])), h.modelDigest,
      record('Origin', [h.initialOperation.kind, h.initialOperation.state])]);
    return hexDigest(encode(record('V53.Session.2', [body.formatVersion, body.modelDigest, canonicalSnapshotDto(body.snapshot),
      record('V53.Journal.2', [journal.formatVersion, header, sequence(journal.entries.map(e => e.entryDigest))])])));
  } catch (error) { throw new SessionError('SESSION_FORMAT', error.message); }
}

function validateRelationship(modelDigest, snapshot, journal) {
  if (snapshot.modelDigest !== modelDigest || journal.header?.modelDigest !== modelDigest) throw new SessionError('SESSION_MODEL_MISMATCH', 'Session構成要素のmodelDigestが一致しません。');
  const last = journal.entries.at(-1);
  const stateDigest = semanticStateDigest(snapshot);
  if (!last || last.afterDigest !== stateDigest) throw new SessionError('SESSION_JOURNAL_MISMATCH', 'SnapshotとJournal最終状態が一致しません。');
}

module.exports = { SessionError, exportSession, importSession, snapshotToDto, dtoToSnapshot, digestSession, validateRelationship };

},
"./source-index.cjs":function(module,exports,require){
'use strict';

function buildSourceIndex(ast) {
  const entries = [];
  function visitState(state, prefix) {
    const id = prefix ? `${prefix}.${state.name}` : state.name;
    entries.push(freezeEntry('state', id, state.span));
    for (const member of state.members) if (member.kind === 'StateDeclaration') visitState(member, id);
  }
  for (const declaration of ast.model.declarations) {
    if (declaration.kind === 'StateDeclaration') visitState(declaration, '');
    else if (declaration.kind === 'TransitionDeclaration') entries.push(freezeEntry('transition', declaration.name, declaration.span));
    else if (declaration.kind === 'ValueDeclaration') entries.push(freezeEntry('value', declaration.name, declaration.span));
    else if (declaration.kind === 'EventDeclaration') entries.push(freezeEntry('event', declaration.name, declaration.span));
  }
  entries.sort((a, b) => a.start - b.start || a.end - b.end || utf8Compare(a.id, b.id));
  return Object.freeze(entries);
}

function findSourceEntry(index, kind, id) { return index.find((entry) => entry.kind === kind && entry.id === id) || null; }
function sourceEntryAt(index, offset) {
  const matches = index.filter((entry) => offset >= entry.start && offset <= entry.end);
  matches.sort((a, b) => (a.end - a.start) - (b.end - b.start) || kindOrder(a.kind) - kindOrder(b.kind));
  return matches[0] || null;
}
function freezeEntry(kind, id, span) { return Object.freeze({ kind, id, start: span.start, end: span.end }); }
function kindOrder(kind) { return kind === 'transition' ? 0 : kind === 'state' ? 1 : 2; }
function utf8Compare(a, b) { return Buffer.from(a, 'utf8').compare(Buffer.from(b, 'utf8')); }

module.exports = { buildSourceIndex, findSourceEntry, sourceEntryAt };

},
"./source.cjs":function(module,exports,require){
'use strict';
const { DppDiagnosticError } = require('./diagnostic.cjs');
const { hexDigest } = require('./canonical.cjs');
function decodeSource(bytes, file = '<memory>') {
  const input = ArrayBuffer.isView(bytes) ? new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength) : new Uint8Array(bytes);
  try { return new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(input); }
  catch { throw new DppDiagnosticError({ code: 'LEX_INVALID_UTF8', severity: 'error', phase: 'lex', file,
    documentRevision: hexDigest(input), startOffset: 0, endOffset: 0, message: 'DSLファイルが正しいUTF-8ではありません。' }); }
}
module.exports = { decodeSource };

},
"./test-format.cjs":function(module,exports,require){
'use strict';

const OPERATIONS = new Set(['start', 'dispatch', 'setInputs', 'advance', 'undo', 'redo']);
const { parseJsonUnique } = require('./json.cjs');

function compileTestSuite(text, compilation) {
  const diagnostics = []; let document;
  try { document = parseJsonUnique(text); } catch (error) { return result(null, [diag(error.code === 'EVENT_ARGUMENT_DUPLICATE' ? error.code : 'TEST_PARSE_JSON', error.message, '')]); }
  if (!document || document.format !== 'dpp-test-1' || !Array.isArray(document.cases)) return result(null, [diag('TEST_FORMAT', 'formatはdpp-test-1、casesは配列で指定します。', '')]);
  if (!compilation?.ok) return result(null, [diag('TEST_MODEL_INVALID', '成功したモデルコンパイル結果が必要です。', '')]);
  if (document.modelDigest && document.modelDigest !== compilation.modelDigest) diagnostics.push(diag('TEST_MODEL_MISMATCH', 'テストのmodelDigestがモデルと一致しません。', 'modelDigest'));
  const fields = (obj, allowed, path) => {
    if (!obj || typeof obj !== 'object' || Array.isArray(obj)) { diagnostics.push(diag('TEST_FIELD_TYPE', 'オブジェクトを指定してください。', path)); return; }
    for (const key of Object.keys(obj)) if (!allowed.includes(key)) diagnostics.push(diag('TEST_UNKNOWN_FIELD', `未対応のフィールドです: ${key}`, path ? `${path}.${key}` : key));
  };
  fields(document, ['format', 'modelDigest', 'cases'], '');
  const stateNames = new Set(compilation.ir.states.map((item) => item.name)); const eventNames = new Set(compilation.ir.events.map((item) => item.name));
  const values = new Map(compilation.ir.values.map((item) => [item.name, item])); const ids = new Set();
  document.cases.forEach((testCase, ci) => {
    const base = `cases[${ci}]`;
    fields(testCase, ["id", "operations"], base);
    if (!testCase || typeof testCase.id !== 'string' || !testCase.id) diagnostics.push(diag('TEST_CASE_ID', 'Case IDが必要です。', `${base}.id`));
    else if (ids.has(testCase.id)) diagnostics.push(diag('TEST_CASE_DUPLICATE', `Case ID ${testCase.id}が重複しています。`, `${base}.id`)); else ids.add(testCase.id);
    if (!Array.isArray(testCase?.operations) || testCase.operations.length === 0) { diagnostics.push(diag('TEST_CASE_EMPTY', '一つ以上の操作が必要です。', `${base}.operations`)); return; }
    testCase.operations.forEach((operation, oi) => {
      const at = `${base}.operations[${oi}]`;
      const allowed = {start:['inputs'],dispatch:['event','arguments','inputs'],setInputs:['inputs'],advance:['duration'],undo:[],redo:[]};
      fields(operation, ['kind','expect',...(Object.hasOwn(allowed,operation?.kind) ? allowed[operation.kind] : [])], at);
      if (operation && Object.hasOwn(operation, 'expect')) {
        fields(operation.expect, ['code','state','variables','inputs'], `${at}.expect`);
        const ex = operation.expect;
        if (ex && typeof ex === 'object') {
          if (Object.hasOwn(ex,'code') && typeof ex.code !== 'string') diagnostics.push(diag('TEST_FIELD_TYPE','codeは文字列です。',`${at}.expect.code`));
          if (Object.hasOwn(ex,'state') && ex.state !== null && typeof ex.state !== 'string') diagnostics.push(diag('TEST_FIELD_TYPE','stateは文字列またはnullです。',`${at}.expect.state`));
          for (const group of ['inputs','variables']) if (Object.hasOwn(ex,group)) {
            fields(ex[group], [...values.keys()], `${at}.expect.${group}`);
            if (ex[group] && typeof ex[group] === 'object') for (const [name,value] of Object.entries(ex[group])) fields(value,['type','value'],`${at}.expect.${group}.${name}`);
          }
        }
      }
      if (!operation || !OPERATIONS.has(operation.kind)) diagnostics.push(diag('TEST_OPERATION', `未対応の操作です: ${operation?.kind}`, `${at}.kind`));
      if (operation?.kind === 'dispatch' && !eventNames.has(operation.event)) diagnostics.push(diag('TEST_EVENT_UNDEFINED', `イベント${operation.event}は未定義です。`, `${at}.event`));
      if (operation?.expect?.state && !stateNames.has(operation.expect.state)) diagnostics.push(diag('TEST_STATE_UNDEFINED', `状態${operation.expect.state}は未定義です。`, `${at}.expect.state`));
      for (const group of ['variables', 'inputs']) if (operation?.expect?.[group]) for (const [name, expected] of Object.entries(operation.expect[group])) {
        const definition = values.get(name); const path = `${at}.expect.${group}.${name}`;
        if (!definition) diagnostics.push(diag('TEST_VALUE_UNDEFINED', `${name}は未定義です。`, path));
        else if (!expected || expected.type !== definition.type) diagnostics.push(diag('TEST_VALUE_TYPE', `${name}の期待型は${definition.type}です。`, path));
      }
    });
  });
  return result(diagnostics.length ? null : deepFreeze(document.cases), diagnostics, document);
}

function result(cases, diagnostics, document = null) { return Object.freeze({ ok: diagnostics.length === 0, cases, document, diagnostics: Object.freeze(diagnostics.map(Object.freeze)) }); }
function diag(code, message, path) { return { code, severity: 'error', phase: 'test', message, path }; }
function deepFreeze(value) { if (value && typeof value === 'object' && !Object.isFrozen(value)) { Object.freeze(value); Object.values(value).forEach(deepFreeze); } return value; }

module.exports = { compileTestSuite, OPERATIONS };
},
"./test-runner.cjs":function(module,exports,require){
'use strict';

const { V53Engine } = require('./engine.cjs');

class TestRunnerError extends Error {
  constructor(code, message) { super(message); this.name = 'TestRunnerError'; this.code = code; }
}

function runCases(compilation, cases) {
  if (!compilation?.ok) throw new TestRunnerError('RUNNER_MODEL_INVALID', '成功したコンパイル結果が必要です。');
  if (!Array.isArray(cases)) throw new TestRunnerError('RUNNER_CASES_INVALID', 'casesは配列で指定します。');
  const ids = new Set();
  const results = cases.map((testCase, caseIndex) => {
    const id = testCase?.id;
    if (typeof id !== 'string' || id.length === 0 || ids.has(id)) return runnerError(id || `#${caseIndex}`, 'RUNNER_CASE_ID', 'Case IDが空または重複しています。');
    ids.add(id);
    if (!Array.isArray(testCase.operations) || testCase.operations.length === 0) return runnerError(id, 'RUNNER_EMPTY_CASE', '一つ以上の操作が必要です。');
    const engine = new V53Engine(compilation); const steps = [];
    try {
      for (let index = 0; index < testCase.operations.length; index += 1) {
        const specification = testCase.operations[index];
        const actual = execute(engine, specification);
        const comparison = compareResult(actual, specification.expect || { code: 'OK' }, engine);
        steps.push(Object.freeze({ index, operation: specification.kind, pass: comparison.length === 0, actualCode: actual.code, differences: Object.freeze(comparison) }));
        if (comparison.length) return freezeCase({ id, status: 'FAIL', steps, journal: engine.getJournal() });
      }
      return freezeCase({ id, status: 'PASS', steps, journal: engine.getJournal() });
    } catch (error) {
      steps.push(Object.freeze({ index: steps.length, operation: testCase.operations[steps.length]?.kind || '', pass: false, actualCode: 'RUNNER_ERROR', differences: Object.freeze([error.message]) }));
      return freezeCase({ id, status: 'ERROR', code: error.code || 'RUNNER_INTERNAL', steps, journal: engine.getJournal() });
    }
  });
  return Object.freeze({
    total: results.length, pass: results.filter((item) => item.status === 'PASS').length,
    fail: results.filter((item) => item.status === 'FAIL').length,
    error: results.filter((item) => item.status === 'ERROR').length,
    results: Object.freeze(results),
  });
}

function execute(engine, operation) {
  if (!operation || typeof operation.kind !== 'string') throw new TestRunnerError('RUNNER_OPERATION', '操作kindがありません。');
  if (operation.kind === 'start') return engine.start(operation.inputs || {});
  if (operation.kind === 'dispatch') return engine.dispatch(operation.event, operation.arguments || {}, operation.inputs);
  if (operation.kind === 'setInputs') return engine.setInputs(operation.inputs || {});
  if (operation.kind === 'advance') return engine.advance(operation.duration);
  if (operation.kind === 'undo') return engine.undo();
  if (operation.kind === 'redo') return engine.redo();
  throw new TestRunnerError('RUNNER_OPERATION', `未対応の操作です: ${operation.kind}`);
}

function compareResult(actual, expected, engine) {
  // ux2: a rejected step (EVENT_UNHANDLED / EVENT_GUARD_REJECTED ...) returns no snapshot; its values are the committed (unchanged) ones
  const snap = actual.snapshot || (!actual.ok && engine && typeof engine.getSnapshot === 'function' ? engine.getSnapshot() : null);
  const differences = []; const expectedCode = expected.code || 'OK';
  if (actual.code !== expectedCode) differences.push(`code: expected ${expectedCode}, actual ${actual.code}`);
  if (Object.hasOwn(expected, 'state') && actual.state !== expected.state) differences.push(`state: expected ${expected.state}, actual ${actual.state}`);
  if (expected.variables) compareValues(snap?.variables, expected.variables, 'variables', differences);
  if (expected.inputs) compareValues(snap?.inputs, expected.inputs, 'inputs', differences);
  return differences;
}

function compareValues(actualMap, expected, label, differences) {
  if (!actualMap) { differences.push(`${label}: the result has no snapshot (the model was not started)`); return; }
  for (const [name, value] of Object.entries(expected)) {
    const actual = actualMap.get(name);
    if (!actual || actual.type !== value?.type || !Object.is(actual.value, value?.value)) differences.push(`${label}.${name}: expected ${format(value)}, actual ${format(actual)}`);
  }
}

function runnerError(id, code, message) { return freezeCase({ id, status: 'ERROR', code, steps: [], journal: null, message }); }
function freezeCase(value) { return Object.freeze({ ...value, steps: Object.freeze([...value.steps]) }); }
function format(value) { return value === undefined ? '<missing>' : JSON.stringify(value); }

module.exports = { TestRunnerError, runCases, execute, compareResult };

},
"./versions.cjs":function(module,exports,require){
'use strict';
const VERSIONS=Object.freeze({language:'dpp-1.0',semantics:'v53-1.0',numericProfile:'finite-binary64-safe-int',snapshot:'V53-Snapshot-1',journal:'V53-Journal-2',session:'V53-Session-2',canonicalProfile:'V53-CP1.1',diagnostics:'V53-Diagnostics-1'});
module.exports={VERSIONS};

},
"./wire.cjs":function(module,exports,require){
'use strict';

const { record, sequence, typed, encode } = require('./canonical.cjs');

function closed(value, required, optional = []) {
  if (!value || Object.prototype.toString.call(value) !== '[object Object]'
      || required.some(key => !Object.hasOwn(value, key))
      || Object.keys(value).some(key => !required.includes(key) && !optional.includes(key))) throw new TypeError('閉じたrecord形式に一致しません。');
}
function scalar(value) {
  let result;
  if (['boolean', 'string', 'number'].includes(typeof value)) result = value;
  else {
    closed(value, ['type', 'value']);
    if (typeof value.type !== 'string' || !value.type) throw new TypeError('型名が必要です。');
    result = typed(value.type, value.value);
  }
  encode(result);
  return result;
}
function pairs(value, convert) {
  if (!Array.isArray(value)) throw new TypeError('entry配列が必要です。');
  const seen = new Set();
  const entries = value.map(pair => {
    if (!Array.isArray(pair) || pair.length !== 2 || typeof pair[0] !== 'string' || seen.has(pair[0])) throw new TypeError('entry名が不正または重複しています。');
    seen.add(pair[0]);
    return [pair[0], convert(pair[1])];
  });
  entries.sort(([a], [b]) => Buffer.from(a).compare(Buffer.from(b)));
  return sequence(entries.map(([name, item]) => record('Entry', [name, item])));
}
function stringSet(value) {
  if (!Array.isArray(value) || value.some(x => typeof x !== 'string') || new Set(value).size !== value.length) throw new TypeError('文字列集合が不正です。');
  return sequence(value.slice().sort((a, b) => Buffer.from(a).compare(Buffer.from(b))));
}
function canonicalSnapshotDto(dto) {
  const fields = ['modelDigest', 'leafState', 'inputs', 'variables', 'constants', 'logicalTime', 'timers', 'macrostepCount', 'stateCoverage', 'transitionCoverage', 'historyCursor'];
  closed(dto, fields, ['snapshotVersion', 'snapshotDigest']);
  for (const key of ['logicalTime', 'macrostepCount', 'historyCursor']) if (!Number.isSafeInteger(dto[key]) || dto[key] < 0) throw new TypeError('Snapshot計数が不正です。');
  for (const key of ['modelDigest', 'leafState']) if (typeof dto[key] !== 'string') throw new TypeError('Snapshot識別子が不正です。');
  const values = value => { closed(value, ['type', 'value']); return scalar(value); };
  const timers = value => {
    closed(value, ['running', 'deadline']);
    if (typeof value.running !== 'boolean') throw new TypeError('timer状態が不正です。');
    return record('RuntimeTimer', [value.running, typed('duration', value.deadline)]);
  };
  const optional = key => {
    if (dto[key] !== undefined && typeof dto[key] !== 'string') throw new TypeError('Snapshot版/digestが不正です。');
    return record('OptionalString', [dto[key] !== undefined, dto[key] ?? '']);
  };
  return record('V53.SnapshotPayload.2', [optional('snapshotVersion'), dto.modelDigest, dto.leafState,
    pairs(dto.inputs, values), pairs(dto.variables, values), pairs(dto.constants, values),
    typed('duration', dto.logicalTime), pairs(dto.timers, timers), dto.macrostepCount,
    stringSet(dto.stateCoverage), stringSet(dto.transitionCoverage), dto.historyCursor, optional('snapshotDigest')]);
}
module.exports = { closed, scalar, canonicalSnapshotDto };

},
};
const __cache={};
function __require(name){
 if(name==='node:fs'||name==='fs')return __nodeStub;
 if(name==='node:path'||name==='path')return __path;
 const key=name.replace(/^\.\//,'./');
 if(__cache[key])return __cache[key].exports;
 const def=__defs[key];if(!def)throw new Error('module not found: '+name);
 const module={exports:{}};__cache[key]=module;def.call(module.exports,module,module.exports,__require);return module.exports}
const _v53=__require('./index.cjs');if(typeof window!=='undefined')window.V53=_v53;
const _v53_samples={"pump.dpp":"// V53 DSLサンプル。解析・読込後にStartしてください。\nlanguage dpp 1.0;\nmodel PumpController {\n  input ready: bool = false;\n  input fault: bool = false;\n  input requestedSpeed: real = 0.0;\n  const maxSpeed: real = 100.0;\n  var speed: real = 0.0;\n  var starts: int = 0;\n\n  event START;\n  event STOP;\n  event CHECK_FAULT;\n  event RESET;\n\n  initial Pump;\n  state Pump {\n    initial Stopped;\n    invariant speed >= 0.0 AND speed <= maxSpeed;\n    state Stopped {\n      entry { speed = 0.0; }\n      invariant speed == 0.0;\n    }\n    state Running {\n      entry { speed = requestedSpeed; }\n    }\n    state Fault {\n      entry { speed = 0.0; }\n      invariant speed == 0.0;\n    }\n  }\n\n  transition StartPump from Pump.Stopped on START external to Pump.Running priority normal {\n    guard ready AND NOT fault;\n    action { starts = starts + 1; }\n  }\n  transition StopPump from Pump.Running on STOP external to Pump.Stopped priority high {}\n  transition FaultPump from * on CHECK_FAULT external to Pump.Fault priority interrupt {\n    guard fault;\n  }\n  transition ResetPump from Pump.Fault on RESET external to Pump.Stopped priority high {\n    guard NOT fault;\n  }\n}\n","timed-drive.dpp":"// V53 DSLのタイマー・型付きイベントサンプル。解析・読込後にStartしてください。\nlanguage dpp 1.0;\n\nmodel TimedDrive {\n  enum RunMode {\n    Manual;\n    Automatic;\n  }\n\n  input enabled: bool = false;\n  var mode: RunMode = RunMode.Manual;\n  var targetSpeed: real = 0.0;\n  const StartTimeout: duration = 500ms;\n\n  event START(speed: real, requestedMode: RunMode);\n  event STOP;\n\n  initial Drive;\n  state Drive {\n    initial Stopped;\n\n    state Stopped {\n      entry { targetSpeed = 0.0; }\n    }\n\n    state Starting {\n      timer startDeadline;\n      entry { start Drive.Starting.startDeadline for StartTimeout; }\n      exit { cancel Drive.Starting.startDeadline; }\n    }\n\n    state Running {\n      invariant targetSpeed >= 0.0;\n    }\n\n    state Fault {\n      entry { targetSpeed = 0.0; }\n    }\n  }\n\n  transition Begin from Drive.Stopped on START external to Drive.Starting priority normal {\n    guard enabled AND speed >= 0.0;\n    action {\n      targetSpeed = speed;\n      mode = requestedMode;\n    }\n  }\n\n  transition Started from Drive.Starting on auto external to Drive.Running priority normal {\n    guard targetSpeed > 0.0;\n  }\n\n  transition StartTimedOut from Drive.Starting on timeout(Drive.Starting.startDeadline)\n      external to Drive.Fault priority high { }\n\n  transition Stop from Drive on STOP external to Drive.Stopped priority high { }\n}\n","ethercat-master.dpp":"// EtherCATマスタ制御のV53検証モデル。\n// 実フレーム送受信やEtherCAT規格適合を保証する実装ではない。\nlanguage dpp 1.0;\n\nmodel EtherCATMaster {\n  input linkUp: bool = false;\n  input configOk: bool = false;\n  input dcRequired: bool = true;\n  input dcLocked: bool = false;\n  input inputsValid: bool = false;\n  input outputsAllowed: bool = false;\n\n  var slaveCount: int = 0;\n  var expectedWkc: int = 0;\n  var cycleCount: int = 0;\n  var retryCount: int = 0;\n  var recoveryCount: int = 0;\n  var errorCode: int = 0;\n  var outputsEnabled: bool = false;\n  var processImageValid: bool = false;\n  const LinkTimeout: duration = 2s;\n\n  event START;\n  event LINK_READY;\n  event SCAN_DONE(count: int, expected: int);\n  event CONFIGURED;\n  event AL_ACK;\n  event MAILBOX_READY;\n  event PDO_READY;\n  event DC_READY;\n  event INPUTS_VALID;\n  event OP_ACK;\n  event CYCLE(actualWkc: int);\n  event WKC_BAD(actualWkc: int);\n  event WKC_CHECK(actualWkc: int);\n  event LINK_LOST;\n  event LINK_RESTORED;\n  event AL_ERROR(code: int);\n  event STOP;\n  event RESTART;\n\n  initial Master;\n  state Master {\n    initial Offline;\n    invariant slaveCount >= 0 AND expectedWkc >= 0;\n\n    state Offline {\n      entry { outputsEnabled = false; processImageValid = false; }\n      invariant NOT outputsEnabled;\n    }\n\n    state Startup {\n      initial LinkCheck;\n      state LinkCheck {\n        timer watchdog;\n        entry { start Master.Startup.LinkCheck.watchdog for LinkTimeout; }\n        exit { cancel Master.Startup.LinkCheck.watchdog; }\n      }\n      state Scan { }\n      state Configure { }\n    }\n\n    state Init {\n      initial Request;\n      state Request { }\n      state WaitAck { }\n    }\n\n    state PreOp {\n      initial Mailbox;\n      state Mailbox { }\n      state Mapping { }\n    }\n\n    state SafeOp {\n      initial Request;\n      state Request { }\n      state DcSync { }\n      state InputCheck { }\n    }\n\n    state Operational {\n      initial Request;\n      exit { outputsEnabled = false; processImageValid = false; }\n      state Request { }\n      state Cyclic {\n        entry { outputsEnabled = true; processImageValid = true; retryCount = 0; }\n        invariant outputsEnabled AND processImageValid;\n      }\n      state WkcRecovery {\n        entry { outputsEnabled = false; processImageValid = false; retryCount = retryCount + 1; }\n        invariant retryCount <= 3;\n      }\n    }\n\n    state Recovery {\n      initial LinkWait;\n      entry { recoveryCount = recoveryCount + 1; outputsEnabled = false; }\n      state LinkWait { }\n      state Reinitialize { }\n    }\n\n    state Error {\n      entry { outputsEnabled = false; processImageValid = false; }\n      invariant NOT outputsEnabled;\n    }\n\n    state Stopped {\n      entry { outputsEnabled = false; processImageValid = false; }\n    }\n  }\n\n  transition StartMaster from Master.Offline on START external to Master.Startup priority normal {\n    guard linkUp;\n  }\n  transition LinkReady from Master.Startup.LinkCheck on LINK_READY external to Master.Startup.Scan priority normal {\n    guard linkUp;\n  }\n  transition LinkTimeoutFault from Master.Startup.LinkCheck on timeout(Master.Startup.LinkCheck.watchdog) external to Master.Error priority interrupt {\n    action { errorCode = 16; }\n  }\n  transition ScanDone from Master.Startup.Scan on SCAN_DONE external to Master.Startup.Configure priority normal {\n    guard count > 0 AND expected > 0;\n    action { slaveCount = count; expectedWkc = expected; }\n  }\n  transition ConfigurationDone from Master.Startup.Configure on CONFIGURED external to Master.Init priority normal {\n    guard configOk;\n  }\n  transition SendInitRequest from Master.Init.Request on auto external to Master.Init.WaitAck priority normal { }\n  transition InitAcknowledged from Master.Init.WaitAck on AL_ACK external to Master.PreOp priority normal { }\n  transition MailboxReady from Master.PreOp.Mailbox on MAILBOX_READY external to Master.PreOp.Mapping priority normal { }\n  transition PdoReady from Master.PreOp.Mapping on PDO_READY external to Master.SafeOp priority normal {\n    guard configOk;\n  }\n  transition SafeOpWithDc from Master.SafeOp.Request on auto external to Master.SafeOp.DcSync priority normal {\n    guard dcRequired;\n  }\n  transition SafeOpWithoutDc from Master.SafeOp.Request on auto external to Master.SafeOp.InputCheck priority normal {\n    guard NOT dcRequired;\n  }\n  transition DcReady from Master.SafeOp.DcSync on DC_READY external to Master.SafeOp.InputCheck priority normal {\n    guard dcLocked;\n  }\n  transition InputsAccepted from Master.SafeOp.InputCheck on INPUTS_VALID external to Master.Operational priority normal {\n    guard inputsValid;\n  }\n  transition OperationalAcknowledged from Master.Operational.Request on OP_ACK external to Master.Operational.Cyclic priority normal {\n    guard outputsAllowed;\n  }\n  transition GoodCycle from Master.Operational.Cyclic on CYCLE internal priority normal {\n    guard actualWkc == expectedWkc;\n    action { cycleCount = cycleCount + 1; }\n  }\n  transition WorkingCounterFault from Master.Operational.Cyclic on WKC_BAD external to Master.Operational.WkcRecovery priority interrupt {\n    guard actualWkc != expectedWkc;\n  }\n  transition WorkingCounterRecovered from Master.Operational.WkcRecovery on WKC_CHECK external to Master.Operational.Cyclic priority high {\n    guard actualWkc == expectedWkc;\n  }\n  transition WorkingCounterRetry from Master.Operational.WkcRecovery on WKC_CHECK internal priority normal {\n    guard actualWkc != expectedWkc AND retryCount < 3;\n    action { retryCount = retryCount + 1; }\n  }\n  transition WorkingCounterFatal from Master.Operational.WkcRecovery on WKC_CHECK external to Master.Error priority high {\n    guard actualWkc != expectedWkc AND retryCount >= 3;\n    action { errorCode = 27; }\n  }\n  transition OperationalLinkLost from Master.Operational.* on LINK_LOST external to Master.Recovery priority interrupt {\n    guard NOT linkUp;\n  }\n  transition LinkRestored from Master.Recovery.LinkWait on LINK_RESTORED external to Master.Recovery.Reinitialize priority high {\n    guard linkUp;\n  }\n  transition Reinitialize from Master.Recovery.Reinitialize on auto external to Master.Startup priority normal { }\n  transition AnyAlError from * on AL_ERROR external to Master.Error priority interrupt {\n    action { errorCode = code; }\n  }\n  transition StopAll from * on STOP external to Master.Stopped priority high { }\n  transition Restart from Master.Stopped on RESTART external to Master.Startup priority normal {\n    guard linkUp;\n  }\n}\n","ethercat-master.tests.json":"{\n  \"format\": \"dpp-test-1\",\n  \"cases\": [\n    {\n      \"id\": \"NORMAL_OPERATION_AND_WKC_RECOVERY\",\n      \"operations\": [\n        { \"kind\": \"start\", \"inputs\": { \"linkUp\": true, \"configOk\": true, \"dcRequired\": true, \"dcLocked\": true, \"inputsValid\": true, \"outputsAllowed\": true }, \"expect\": { \"state\": \"Master.Offline\" } },\n        { \"kind\": \"dispatch\", \"event\": \"START\", \"expect\": { \"state\": \"Master.Startup.LinkCheck\" } },\n        { \"kind\": \"dispatch\", \"event\": \"LINK_READY\", \"expect\": { \"state\": \"Master.Startup.Scan\" } },\n        { \"kind\": \"dispatch\", \"event\": \"SCAN_DONE\", \"arguments\": { \"count\": 4, \"expected\": 8 }, \"expect\": { \"state\": \"Master.Startup.Configure\", \"variables\": { \"slaveCount\": { \"type\": \"int\", \"value\": 4 }, \"expectedWkc\": { \"type\": \"int\", \"value\": 8 } } } },\n        { \"kind\": \"dispatch\", \"event\": \"CONFIGURED\", \"expect\": { \"state\": \"Master.Init.WaitAck\" } },\n        { \"kind\": \"dispatch\", \"event\": \"AL_ACK\", \"expect\": { \"state\": \"Master.PreOp.Mailbox\" } },\n        { \"kind\": \"dispatch\", \"event\": \"MAILBOX_READY\", \"expect\": { \"state\": \"Master.PreOp.Mapping\" } },\n        { \"kind\": \"dispatch\", \"event\": \"PDO_READY\", \"expect\": { \"state\": \"Master.SafeOp.DcSync\" } },\n        { \"kind\": \"dispatch\", \"event\": \"DC_READY\", \"expect\": { \"state\": \"Master.SafeOp.InputCheck\" } },\n        { \"kind\": \"dispatch\", \"event\": \"INPUTS_VALID\", \"expect\": { \"state\": \"Master.Operational.Request\" } },\n        { \"kind\": \"dispatch\", \"event\": \"OP_ACK\", \"expect\": { \"state\": \"Master.Operational.Cyclic\", \"variables\": { \"outputsEnabled\": { \"type\": \"bool\", \"value\": true } } } },\n        { \"kind\": \"dispatch\", \"event\": \"CYCLE\", \"arguments\": { \"actualWkc\": 8 }, \"expect\": { \"state\": \"Master.Operational.Cyclic\", \"variables\": { \"cycleCount\": { \"type\": \"int\", \"value\": 1 } } } },\n        { \"kind\": \"dispatch\", \"event\": \"WKC_BAD\", \"arguments\": { \"actualWkc\": 6 }, \"expect\": { \"state\": \"Master.Operational.WkcRecovery\", \"variables\": { \"retryCount\": { \"type\": \"int\", \"value\": 1 }, \"outputsEnabled\": { \"type\": \"bool\", \"value\": false } } } },\n        { \"kind\": \"dispatch\", \"event\": \"WKC_CHECK\", \"arguments\": { \"actualWkc\": 8 }, \"expect\": { \"state\": \"Master.Operational.Cyclic\", \"variables\": { \"retryCount\": { \"type\": \"int\", \"value\": 0 } } } }\n      ]\n    },\n    {\n      \"id\": \"LINK_TIMEOUT\",\n      \"operations\": [\n        { \"kind\": \"start\", \"inputs\": { \"linkUp\": true }, \"expect\": { \"state\": \"Master.Offline\" } },\n        { \"kind\": \"dispatch\", \"event\": \"START\", \"expect\": { \"state\": \"Master.Startup.LinkCheck\" } },\n        { \"kind\": \"advance\", \"duration\": 2000000, \"expect\": { \"state\": \"Master.Error\", \"variables\": { \"errorCode\": { \"type\": \"int\", \"value\": 16 } } } },\n        { \"kind\": \"undo\", \"expect\": { \"state\": \"Master.Startup.LinkCheck\", \"variables\": { \"errorCode\": { \"type\": \"int\", \"value\": 0 } } } },\n        { \"kind\": \"redo\", \"expect\": { \"state\": \"Master.Error\", \"variables\": { \"errorCode\": { \"type\": \"int\", \"value\": 16 } } } }\n      ]\n    },\n    {\n      \"id\": \"GLOBAL_STOP_AND_RESTART\",\n      \"operations\": [\n        { \"kind\": \"start\", \"inputs\": { \"linkUp\": true }, \"expect\": { \"state\": \"Master.Offline\" } },\n        { \"kind\": \"dispatch\", \"event\": \"STOP\", \"expect\": { \"state\": \"Master.Stopped\" } },\n        { \"kind\": \"dispatch\", \"event\": \"RESTART\", \"expect\": { \"state\": \"Master.Startup.LinkCheck\" } }\n      ]\n    },\n    {\n      \"id\": \"TYPED_AL_ERROR\",\n      \"operations\": [\n        { \"kind\": \"start\", \"expect\": { \"state\": \"Master.Offline\" } },\n        { \"kind\": \"dispatch\", \"event\": \"AL_ERROR\", \"arguments\": { \"code\": 4660 }, \"expect\": { \"state\": \"Master.Error\", \"variables\": { \"errorCode\": { \"type\": \"int\", \"value\": 4660 }, \"outputsEnabled\": { \"type\": \"bool\", \"value\": false } } } }\n      ]\n    }\n  ]\n}\n","BatteryManager.dpp":"language dpp 1.0;\nmodel BatteryManager {\n  event ABORT_DONE;\n  event ARM;\n  event BALANCED;\n  event BALANCE_REQ;\n  event BMS_ALERT;\n  event BOOST_END;\n  event BOOST_REQ;\n  event BOOT_OK;\n  event BRAKE;\n  event BRAKE_END;\n  event CAL_DONE;\n  event CC_DOWN;\n  event CC_UP;\n  event CHECK_NG;\n  event CHECK_OK;\n  event CLEARED;\n  event COMM_OK;\n  event COMM_TIMEOUT;\n  event CONFIRM;\n  event COOLED;\n  event DIAG;\n  event DISARM;\n  event DONE;\n  event ECO_OFF;\n  event ECO_ON;\n  event END_DONE;\n  event EXIT;\n  event FULL;\n  event FW;\n  event FW_DONE;\n  event IDLE_TIMEOUT;\n  event IMBALANCE;\n  event I_TAPER;\n  event LARGE_DELTA;\n  event LATCH;\n  event LIMP;\n  event LOAD_OFF;\n  event LOAD_ON;\n  event LOG;\n  event LOG_DONE;\n  event MEASURED;\n  event NG;\n  event OK;\n  event OVER_CURRENT;\n  event OVER_TEMP;\n  event OVER_VOLTAGE;\n  event PAUSE;\n  event PLUG_IN;\n  event POWER_OFF;\n  event RAMP_DONE;\n  event RECOVERED;\n  event REPLACE;\n  event REPLACED;\n  event RESUME;\n  event RETRY;\n  event RETRY_NG;\n  event SERVICE_KEY;\n  event SMALL_DELTA;\n  event SOC_CRIT;\n  event SOC_LOW;\n  event TEMP_CRIT;\n  event TEMP_HIGH;\n  event TEMP_OK;\n  event TEST_FAIL;\n  event TEST_PASS;\n  event THROTTLE;\n  event THROTTLE_0;\n  event TIMEOUT;\n  event UNDER_VOLTAGE;\n  event UNKNOWN;\n  event UNPLUG;\n  event V_MIN_OK;\n  event V_REACHED;\n  event WAKE;\n  event WAKE_NG;\n  event WAKE_OK;\n  initial Init;\n  state Init {\n    initial PowerOn;\n    state PowerOn {}\n    state SelfTest {}\n    state Calibrate {}\n  }\n  state Standby {\n    initial Idle;\n    state Idle {}\n    state Sleep {}\n    state WakeCheck {}\n    state Ready {}\n    state Shutdown {}\n  }\n  state Charging {\n    initial PreCheck;\n    state PreCheck {}\n    state Precharge {}\n    state CC_Low {}\n    state CC_High {}\n    state CV {}\n    state TopOff {}\n    state Paused {}\n    state ThermalWait {}\n    state Derate {}\n    state Aborting {}\n    state CellBalance {}\n    state Complete {}\n  }\n  state Discharging {\n    initial Ramp;\n    state Ramp {}\n    state Normal {}\n    state Boost {}\n    state Eco {}\n    state Limp {}\n    state Regen {}\n    state Coast {}\n    state LowSoC {}\n    state CriticalSoC {}\n    state ThermalLimit {}\n    state Paused {}\n    state Ending {}\n  }\n  state Balancing {\n    initial Measure;\n    state Measure {}\n    state Plan {}\n    state Passive {}\n    state Active {}\n    state Verify {}\n    state Done {}\n  }\n  state Fault {\n    initial Detect;\n    state Detect {}\n    state OverCurrent {}\n    state OverVoltage {}\n    state UnderVoltage {}\n    state OverTemp {}\n    state CommLoss {}\n    state Recovery {}\n    state SafeOff {}\n    state Latched {}\n  }\n  state Service {\n    initial Enter;\n    state Enter {}\n    state Diagnostics {}\n    state FwUpdate {}\n    state CellReplace {}\n    state Calibration {}\n    state Logging {}\n    state Verify {}\n    state Exit {}\n    state Locked {}\n  }\n  transition B0 from Init.PowerOn on BOOT_OK external to Init.SelfTest priority normal {}\n  transition B1 from Init.SelfTest on TEST_PASS external to Init.Calibrate priority normal {}\n  transition B2 from Init.SelfTest on TEST_FAIL external to Fault.Detect priority normal {}\n  transition B3 from Init.Calibrate on CAL_DONE external to Standby.Idle priority normal {}\n  transition B4 from Standby.Idle on IDLE_TIMEOUT external to Standby.Sleep priority normal {}\n  transition B5 from Standby.Sleep on WAKE external to Standby.WakeCheck priority normal {}\n  transition B6 from Standby.WakeCheck on WAKE_OK external to Standby.Idle priority normal {}\n  transition B7 from Standby.WakeCheck on WAKE_NG external to Standby.Sleep priority normal {}\n  transition B8 from Standby.Idle on ARM external to Standby.Ready priority normal {}\n  transition B9 from Standby.Ready on DISARM external to Standby.Idle priority normal {}\n  transition B10 from Standby.Idle on POWER_OFF external to Standby.Shutdown priority normal {}\n  transition B11 from Standby.Ready on PLUG_IN external to Charging.PreCheck priority normal {}\n  transition B12 from Standby.Ready on LOAD_ON external to Discharging.Ramp priority normal {}\n  transition B13 from Standby.Idle on BALANCE_REQ external to Balancing.Measure priority normal {}\n  transition B14 from Standby.Idle on SERVICE_KEY external to Service.Enter priority normal {}\n  transition B15 from Charging.PreCheck on CHECK_OK external to Charging.Precharge priority normal {}\n  transition B16 from Charging.PreCheck on CHECK_NG external to Charging.Aborting priority normal {}\n  transition B17 from Charging.Precharge on V_MIN_OK external to Charging.CC_Low priority normal {}\n  transition B18 from Charging.Precharge on TIMEOUT external to Charging.Aborting priority normal {}\n  transition B19 from Charging.CC_Low on CC_UP external to Charging.CC_High priority normal {}\n  transition B20 from Charging.CC_High on CC_DOWN external to Charging.CC_Low priority normal {}\n  transition B21 from Charging.CC_High on V_REACHED external to Charging.CV priority normal {}\n  transition B22 from Charging.CV on I_TAPER external to Charging.TopOff priority normal {}\n  transition B23 from Charging.TopOff on FULL external to Charging.Complete priority normal {}\n  transition B24 from Charging.CC_High on TEMP_HIGH external to Charging.Derate priority normal {}\n  transition B25 from Charging.Derate on TEMP_OK external to Charging.CC_High priority normal {}\n  transition B26 from Charging.CC_High on PAUSE external to Charging.Paused priority normal {}\n  transition B27 from Charging.Paused on RESUME external to Charging.CC_High priority normal {}\n  transition B28 from Charging.Derate on TEMP_CRIT external to Charging.ThermalWait priority normal {}\n  transition B29 from Charging.ThermalWait on TEMP_OK external to Charging.Derate priority normal {}\n  transition B30 from Charging.CV on IMBALANCE external to Charging.CellBalance priority normal {}\n  transition B31 from Charging.CellBalance on BALANCED external to Charging.CV priority normal {}\n  transition B32 from Charging.Paused on UNPLUG external to Charging.Aborting priority normal {}\n  transition B33 from Charging.Aborting on ABORT_DONE external to Standby.Idle priority normal {}\n  transition B34 from Charging.Complete on UNPLUG external to Standby.Idle priority normal {}\n  transition B35 from Discharging.Ramp on RAMP_DONE external to Discharging.Normal priority normal {}\n  transition B36 from Discharging.Normal on BOOST_REQ external to Discharging.Boost priority normal {}\n  transition B37 from Discharging.Boost on BOOST_END external to Discharging.Normal priority normal {}\n  transition B38 from Discharging.Normal on ECO_ON external to Discharging.Eco priority normal {}\n  transition B39 from Discharging.Eco on ECO_OFF external to Discharging.Normal priority normal {}\n  transition B40 from Discharging.Normal on BRAKE external to Discharging.Regen priority normal {}\n  transition B41 from Discharging.Regen on BRAKE_END external to Discharging.Normal priority normal {}\n  transition B42 from Discharging.Normal on THROTTLE_0 external to Discharging.Coast priority normal {}\n  transition B43 from Discharging.Coast on THROTTLE external to Discharging.Normal priority normal {}\n  transition B44 from Discharging.Normal on SOC_LOW external to Discharging.LowSoC priority normal {}\n  transition B45 from Discharging.LowSoC on SOC_CRIT external to Discharging.CriticalSoC priority normal {}\n  transition B46 from Discharging.CriticalSoC on LIMP external to Discharging.Limp priority normal {}\n  transition B47 from Discharging.Limp on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B48 from Discharging.Normal on TEMP_HIGH external to Discharging.ThermalLimit priority normal {}\n  transition B49 from Discharging.ThermalLimit on TEMP_OK external to Discharging.Normal priority normal {}\n  transition B50 from Discharging.Normal on PAUSE external to Discharging.Paused priority normal {}\n  transition B51 from Discharging.Paused on RESUME external to Discharging.Normal priority normal {}\n  transition B52 from Discharging.Normal on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B53 from Discharging.LowSoC on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B54 from Discharging.Ending on END_DONE external to Standby.Idle priority normal {}\n  transition B55 from Balancing.Measure on MEASURED external to Balancing.Plan priority normal {}\n  transition B56 from Balancing.Plan on SMALL_DELTA external to Balancing.Passive priority normal {}\n  transition B57 from Balancing.Plan on LARGE_DELTA external to Balancing.Active priority normal {}\n  transition B58 from Balancing.Passive on DONE external to Balancing.Verify priority normal {}\n  transition B59 from Balancing.Active on DONE external to Balancing.Verify priority normal {}\n  transition B60 from Balancing.Verify on RETRY external to Balancing.Plan priority normal {}\n  transition B61 from Balancing.Verify on OK external to Balancing.Done priority normal {}\n  transition B62 from Balancing.Done on EXIT external to Standby.Idle priority normal {}\n  transition B63 from Fault.Detect on UNKNOWN external to Fault.SafeOff priority normal {}\n  transition B64 from Fault.OverCurrent on CLEARED external to Fault.Recovery priority normal {}\n  transition B65 from Fault.OverVoltage on CLEARED external to Fault.Recovery priority normal {}\n  transition B66 from Fault.UnderVoltage on CONFIRM external to Fault.SafeOff priority normal {}\n  transition B67 from Fault.OverTemp on COOLED external to Fault.Recovery priority normal {}\n  transition B68 from Fault.OverTemp on CONFIRM external to Fault.SafeOff priority normal {}\n  transition B69 from Fault.CommLoss on COMM_OK external to Fault.Recovery priority normal {}\n  transition B70 from Fault.CommLoss on TIMEOUT external to Fault.SafeOff priority normal {}\n  transition B71 from Fault.Recovery on RECOVERED external to Standby.Idle priority normal {}\n  transition B72 from Fault.Recovery on RETRY_NG external to Fault.SafeOff priority normal {}\n  transition B73 from Fault.SafeOff on LATCH external to Fault.Latched priority normal {}\n  transition B74 from Fault.SafeOff on SERVICE_KEY external to Service.Enter priority normal {}\n  transition B75 from Service.Enter on DIAG external to Service.Diagnostics priority normal {}\n  transition B76 from Service.Diagnostics on FW external to Service.FwUpdate priority normal {}\n  transition B77 from Service.FwUpdate on FW_DONE external to Service.Verify priority normal {}\n  transition B78 from Service.Diagnostics on REPLACE external to Service.CellReplace priority normal {}\n  transition B79 from Service.CellReplace on REPLACED external to Service.Calibration priority normal {}\n  transition B80 from Service.Calibration on CAL_DONE external to Service.Verify priority normal {}\n  transition B81 from Service.Diagnostics on LOG external to Service.Logging priority normal {}\n  transition B82 from Service.Logging on LOG_DONE external to Service.Diagnostics priority normal {}\n  transition B83 from Service.Verify on OK external to Service.Exit priority normal {}\n  transition B84 from Service.Verify on NG external to Service.Locked priority normal {}\n  transition B85 from Service.Exit on EXIT external to Standby.Idle priority normal {}\n  transition W86 from * on OVER_CURRENT external to Fault.OverCurrent priority interrupt {}\n  transition W87 from * on OVER_VOLTAGE external to Fault.OverVoltage priority interrupt {}\n  transition W88 from * on UNDER_VOLTAGE external to Fault.UnderVoltage priority interrupt {}\n  transition W89 from * on OVER_TEMP external to Fault.OverTemp priority interrupt {}\n  transition W90 from * on COMM_TIMEOUT external to Fault.CommLoss priority interrupt {}\n  transition W91 from * on BMS_ALERT external to Fault.Detect priority interrupt {}\n}\n","BatteryManager3.dpp":"language dpp 1.0;\nmodel BatteryManager {\n  event BATTERY_DEEP;\n  event BATTERY_EXTRA;\n  event ABORT_DONE;\n  event ARM;\n  event BALANCED;\n  event BALANCE_REQ;\n  event BMS_ALERT;\n  event BOOST_END;\n  event BOOST_REQ;\n  event BOOT_OK;\n  event BRAKE;\n  event BRAKE_END;\n  event CAL_DONE;\n  event CC_DOWN;\n  event CC_UP;\n  event CHECK_NG;\n  event CHECK_OK;\n  event CLEARED;\n  event COMM_OK;\n  event COMM_TIMEOUT;\n  event CONFIRM;\n  event COOLED;\n  event DIAG;\n  event DISARM;\n  event DONE;\n  event ECO_OFF;\n  event ECO_ON;\n  event END_DONE;\n  event EXIT;\n  event FULL;\n  event FW;\n  event FW_DONE;\n  event IDLE_TIMEOUT;\n  event IMBALANCE;\n  event I_TAPER;\n  event LARGE_DELTA;\n  event LATCH;\n  event LIMP;\n  event LOAD_OFF;\n  event LOAD_ON;\n  event LOG;\n  event LOG_DONE;\n  event MEASURED;\n  event NG;\n  event OK;\n  event OVER_CURRENT;\n  event OVER_TEMP;\n  event OVER_VOLTAGE;\n  event PAUSE;\n  event PLUG_IN;\n  event POWER_OFF;\n  event RAMP_DONE;\n  event RECOVERED;\n  event REPLACE;\n  event REPLACED;\n  event RESUME;\n  event RETRY;\n  event RETRY_NG;\n  event SERVICE_KEY;\n  event SMALL_DELTA;\n  event SOC_CRIT;\n  event SOC_LOW;\n  event TEMP_CRIT;\n  event TEMP_HIGH;\n  event TEMP_OK;\n  event TEST_FAIL;\n  event TEST_PASS;\n  event THROTTLE;\n  event THROTTLE_0;\n  event TIMEOUT;\n  event UNDER_VOLTAGE;\n  event UNKNOWN;\n  event UNPLUG;\n  event V_MIN_OK;\n  event V_REACHED;\n  event WAKE;\n  event WAKE_NG;\n  event WAKE_OK;\n  initial Init;\n  state Init {\n    initial PowerOn;\n    state PowerOn {}\n    state SelfTest {}\n    state Calibrate {}\n    state HealthCheck {}\n    state Maintenance {\n      initial Idle;\n      state Idle {}\n      state Active {}\n    }\n  }\n  state Standby {\n    initial Idle;\n    state Idle {}\n    state Sleep {}\n    state WakeCheck {}\n    state Ready {}\n    state Shutdown {}\n  }\n  state Charging {\n    initial PreCheck;\n    state PreCheck {}\n    state Precharge {}\n    state CC_Low {}\n    state CC_High {}\n    state CV {}\n    state TopOff {}\n    state Paused {}\n    state ThermalWait {}\n    state Derate {}\n    state Aborting {}\n    state CellBalance {}\n    state Complete {}\n  }\n  state Discharging {\n    initial Ramp;\n    state Ramp {}\n    state Normal {}\n    state Boost {}\n    state Eco {}\n    state Limp {}\n    state Regen {}\n    state Coast {}\n    state LowSoC {}\n    state CriticalSoC {}\n    state ThermalLimit {}\n    state Paused {}\n    state Ending {}\n  }\n  state Balancing {\n    initial Measure;\n    state Measure {}\n    state Plan {}\n    state Passive {}\n    state Active {}\n    state Verify {}\n    state Done {}\n  }\n  state Fault {\n    initial Detect;\n    state Detect {}\n    state OverCurrent {}\n    state OverVoltage {}\n    state UnderVoltage {}\n    state OverTemp {}\n    state CommLoss {}\n    state Recovery {}\n    state SafeOff {}\n    state Latched {}\n  }\n  state Service {\n    initial Enter;\n    state Enter {}\n    state Diagnostics {}\n    state FwUpdate {}\n    state CellReplace {}\n    state Calibration {}\n    state Logging {}\n    state Verify {}\n    state Exit {}\n    state Locked {}\n  }\n  transition B0 from Init.PowerOn on BOOT_OK external to Init.SelfTest priority normal {}\n  transition B1 from Init.SelfTest on TEST_PASS external to Init.Calibrate priority normal {}\n  transition B2 from Init.SelfTest on TEST_FAIL external to Fault.Detect priority normal {}\n  transition B3 from Init.Calibrate on CAL_DONE external to Standby.Idle priority normal {}\n  transition B4 from Standby.Idle on IDLE_TIMEOUT external to Standby.Sleep priority normal {}\n  transition B5 from Standby.Sleep on WAKE external to Standby.WakeCheck priority normal {}\n  transition B6 from Standby.WakeCheck on WAKE_OK external to Standby.Idle priority normal {}\n  transition B7 from Standby.WakeCheck on WAKE_NG external to Standby.Sleep priority normal {}\n  transition B8 from Standby.Idle on ARM external to Standby.Ready priority normal {}\n  transition B9 from Standby.Ready on DISARM external to Standby.Idle priority normal {}\n  transition B10 from Standby.Idle on POWER_OFF external to Standby.Shutdown priority normal {}\n  transition B11 from Standby.Ready on PLUG_IN external to Charging.PreCheck priority normal {}\n  transition B12 from Standby.Ready on LOAD_ON external to Discharging.Ramp priority normal {}\n  transition B13 from Standby.Idle on BALANCE_REQ external to Balancing.Measure priority normal {}\n  transition B14 from Standby.Idle on SERVICE_KEY external to Service.Enter priority normal {}\n  transition B15 from Charging.PreCheck on CHECK_OK external to Charging.Precharge priority normal {}\n  transition B16 from Charging.PreCheck on CHECK_NG external to Charging.Aborting priority normal {}\n  transition B17 from Charging.Precharge on V_MIN_OK external to Charging.CC_Low priority normal {}\n  transition B18 from Charging.Precharge on TIMEOUT external to Charging.Aborting priority normal {}\n  transition B19 from Charging.CC_Low on CC_UP external to Charging.CC_High priority normal {}\n  transition B20 from Charging.CC_High on CC_DOWN external to Charging.CC_Low priority normal {}\n  transition B21 from Charging.CC_High on V_REACHED external to Charging.CV priority normal {}\n  transition B22 from Charging.CV on I_TAPER external to Charging.TopOff priority normal {}\n  transition B23 from Charging.TopOff on FULL external to Charging.Complete priority normal {}\n  transition B24 from Charging.CC_High on TEMP_HIGH external to Charging.Derate priority normal {}\n  transition B25 from Charging.Derate on TEMP_OK external to Charging.CC_High priority normal {}\n  transition B26 from Charging.CC_High on PAUSE external to Charging.Paused priority normal {}\n  transition B27 from Charging.Paused on RESUME external to Charging.CC_High priority normal {}\n  transition B28 from Charging.Derate on TEMP_CRIT external to Charging.ThermalWait priority normal {}\n  transition B29 from Charging.ThermalWait on TEMP_OK external to Charging.Derate priority normal {}\n  transition B30 from Charging.CV on IMBALANCE external to Charging.CellBalance priority normal {}\n  transition B31 from Charging.CellBalance on BALANCED external to Charging.CV priority normal {}\n  transition B32 from Charging.Paused on UNPLUG external to Charging.Aborting priority normal {}\n  transition B33 from Charging.Aborting on ABORT_DONE external to Standby.Idle priority normal {}\n  transition B34 from Charging.Complete on UNPLUG external to Standby.Idle priority normal {}\n  transition B35 from Discharging.Ramp on RAMP_DONE external to Discharging.Normal priority normal {}\n  transition B36 from Discharging.Normal on BOOST_REQ external to Discharging.Boost priority normal {}\n  transition B37 from Discharging.Boost on BOOST_END external to Discharging.Normal priority normal {}\n  transition B38 from Discharging.Normal on ECO_ON external to Discharging.Eco priority normal {}\n  transition B39 from Discharging.Eco on ECO_OFF external to Discharging.Normal priority normal {}\n  transition B40 from Discharging.Normal on BRAKE external to Discharging.Regen priority normal {}\n  transition B41 from Discharging.Regen on BRAKE_END external to Discharging.Normal priority normal {}\n  transition B42 from Discharging.Normal on THROTTLE_0 external to Discharging.Coast priority normal {}\n  transition B43 from Discharging.Coast on THROTTLE external to Discharging.Normal priority normal {}\n  transition B44 from Discharging.Normal on SOC_LOW external to Discharging.LowSoC priority normal {}\n  transition B45 from Discharging.LowSoC on SOC_CRIT external to Discharging.CriticalSoC priority normal {}\n  transition B46 from Discharging.CriticalSoC on LIMP external to Discharging.Limp priority normal {}\n  transition B47 from Discharging.Limp on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B48 from Discharging.Normal on TEMP_HIGH external to Discharging.ThermalLimit priority normal {}\n  transition B49 from Discharging.ThermalLimit on TEMP_OK external to Discharging.Normal priority normal {}\n  transition B50 from Discharging.Normal on PAUSE external to Discharging.Paused priority normal {}\n  transition B51 from Discharging.Paused on RESUME external to Discharging.Normal priority normal {}\n  transition B52 from Discharging.Normal on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B53 from Discharging.LowSoC on LOAD_OFF external to Discharging.Ending priority normal {}\n  transition B54 from Discharging.Ending on END_DONE external to Standby.Idle priority normal {}\n  transition B55 from Balancing.Measure on MEASURED external to Balancing.Plan priority normal {}\n  transition B56 from Balancing.Plan on SMALL_DELTA external to Balancing.Passive priority normal {}\n  transition B57 from Balancing.Plan on LARGE_DELTA external to Balancing.Active priority normal {}\n  transition B58 from Balancing.Passive on DONE external to Balancing.Verify priority normal {}\n  transition B59 from Balancing.Active on DONE external to Balancing.Verify priority normal {}\n  transition B60 from Balancing.Verify on RETRY external to Balancing.Plan priority normal {}\n  transition B61 from Balancing.Verify on OK external to Balancing.Done priority normal {}\n  transition B62 from Balancing.Done on EXIT external to Standby.Idle priority normal {}\n  transition B63 from Fault.Detect on UNKNOWN external to Fault.SafeOff priority normal {}\n  transition B64 from Fault.OverCurrent on CLEARED external to Fault.Recovery priority normal {}\n  transition B65 from Fault.OverVoltage on CLEARED external to Fault.Recovery priority normal {}\n  transition B66 from Fault.UnderVoltage on CONFIRM external to Fault.SafeOff priority normal {}\n  transition B67 from Fault.OverTemp on COOLED external to Fault.Recovery priority normal {}\n  transition B68 from Fault.OverTemp on CONFIRM external to Fault.SafeOff priority normal {}\n  transition B69 from Fault.CommLoss on COMM_OK external to Fault.Recovery priority normal {}\n  transition B70 from Fault.CommLoss on TIMEOUT external to Fault.SafeOff priority normal {}\n  transition B71 from Fault.Recovery on RECOVERED external to Standby.Idle priority normal {}\n  transition B72 from Fault.Recovery on RETRY_NG external to Fault.SafeOff priority normal {}\n  transition B73 from Fault.SafeOff on LATCH external to Fault.Latched priority normal {}\n  transition B74 from Fault.SafeOff on SERVICE_KEY external to Service.Enter priority normal {}\n  transition B75 from Service.Enter on DIAG external to Service.Diagnostics priority normal {}\n  transition B76 from Service.Diagnostics on FW external to Service.FwUpdate priority normal {}\n  transition B77 from Service.FwUpdate on FW_DONE external to Service.Verify priority normal {}\n  transition B78 from Service.Diagnostics on REPLACE external to Service.CellReplace priority normal {}\n  transition B79 from Service.CellReplace on REPLACED external to Service.Calibration priority normal {}\n  transition B80 from Service.Calibration on CAL_DONE external to Service.Verify priority normal {}\n  transition B81 from Service.Diagnostics on LOG external to Service.Logging priority normal {}\n  transition B82 from Service.Logging on LOG_DONE external to Service.Diagnostics priority normal {}\n  transition B83 from Service.Verify on OK external to Service.Exit priority normal {}\n  transition B84 from Service.Verify on NG external to Service.Locked priority normal {}\n  transition B85 from Service.Exit on EXIT external to Standby.Idle priority normal {}\n  transition W86 from * on OVER_CURRENT external to Fault.OverCurrent priority interrupt {}\n  transition W87 from * on OVER_VOLTAGE external to Fault.OverVoltage priority interrupt {}\n  transition W88 from * on UNDER_VOLTAGE external to Fault.UnderVoltage priority interrupt {}\n  transition W89 from * on OVER_TEMP external to Fault.OverTemp priority interrupt {}\n  transition W90 from * on COMM_TIMEOUT external to Fault.CommLoss priority interrupt {}\n  transition W91 from * on BMS_ALERT external to Fault.Detect priority interrupt {}\n  transition B92 from Init.Calibrate on BATTERY_EXTRA external to Init.HealthCheck priority normal {}\n  transition B93 from Init.HealthCheck on BATTERY_DEEP external to Init.Maintenance priority normal {}\n}\n","RoutingStress.dpp":"language dpp 1.0;\nmodel RoutingStress {\n  event E0;\n  event E1;\n  event E2;\n  event E3;\n  event E4;\n  event E5;\n  event E6;\n  event E7;\n  event E8;\n  event E9;\n  event E10;\n  event E11;\n  event E12;\n  event E13;\n  event E14;\n  event E15;\n  event E16;\n  event E17;\n  event E18;\n  event E19;\n  event E20;\n  event E21;\n  event E22;\n  event E23;\n  event E24;\n  event E25;\n  event E26;\n  event E27;\n  event E28;\n  event E29;\n  initial Root;\n  state Root {\n    initial Group0;\n    state Group0 {\n      initial Item0;\n      state Item0 {}\n      state Item1 {}\n      state Item2 {}\n      state Item3 {}\n      state Item4 {}\n    }\n    state Group1 {\n      initial Item0;\n      state Item0 {}\n      state Item1 {}\n      state Item2 {}\n      state Item3 {}\n      state Item4 {}\n    }\n    state Group2 {\n      initial Item0;\n      state Item0 {}\n      state Item1 {}\n      state Item2 {}\n      state Item3 {}\n      state Item4 {}\n    }\n    state Group3 {\n      initial Item0;\n      state Item0 {}\n      state Item1 {}\n      state Item2 {}\n      state Item3 {}\n      state Item4 {}\n    }\n  }\n  transition T0 from Root.Group0 on E0 external to Root.Group1 priority normal {}\n  transition T1 from Root.Group2.Item0 on E1 external to Root.Group3.Item1 priority normal {}\n  transition T2 from Root.Group3.Item2 on E2 external to Root.Group1.Item2 priority normal {}\n  transition T3 from Root.Group0.Item4 on E3 external to Root.Group3.Item3 priority normal {}\n  transition T4 from Root.Group2.Item1 on E4 external to Root.Group1.Item4 priority normal {}\n  transition T5 from Root.Group3.Item3 on E5 external to Root.Group0.Item0 priority normal {}\n  transition T6 from Root.Group1.Item0 on E6 external to Root.Group2.Item1 priority normal {}\n  transition T7 from Root.Group2 on E7 external to Root.Group0.Item2 priority normal {}\n  transition T8 from Root.Group3.Item4 on E8 external to Root.Group2.Item3 priority normal {}\n  transition T9 from Root.Group1.Item1 on E9 external to Root.Group0 priority normal {}\n  transition T10 from Root.Group2.Item3 on E10 external to Root.Group3.Item0 priority normal {}\n  transition T11 from Root.Group0.Item0 on E11 external to Root.Group1.Item1 priority normal {}\n  transition T12 from Root.Group1.Item2 on E12 external to Root.Group3.Item2 priority normal {}\n  transition T13 from Root.Group2.Item4 on E13 external to Root.Group1.Item3 priority normal {}\n  transition T14 from Root.Group0 on E14 external to Root.Group3.Item4 priority normal {}\n  transition T15 from Root.Group1.Item3 on E15 external to Root.Group2.Item0 priority normal {}\n  transition T16 from Root.Group3.Item0 on E16 external to Root.Group0.Item1 priority normal {}\n  transition T17 from Root.Group0.Item2 on E17 external to Root.Group2.Item2 priority normal {}\n  transition T18 from Root.Group1.Item4 on E18 external to Root.Group0 priority normal {}\n  transition T19 from Root.Group3.Item1 on E19 external to Root.Group2.Item4 priority normal {}\n  transition T20 from Root.Group0.Item3 on E20 external to Root.Group1.Item0 priority normal {}\n  transition T21 from Root.Group2 on E21 external to Root.Group3.Item1 priority normal {}\n  transition T22 from Root.Group3.Item2 on E22 external to Root.Group1.Item2 priority normal {}\n  transition T23 from Root.Group0.Item4 on E23 external to Root.Group3.Item3 priority normal {}\n  transition T24 from Root.Group2.Item1 on E24 external to Root.Group1.Item4 priority normal {}\n  transition T25 from Root.Group3.Item3 on E25 external to Root.Group0.Item0 priority normal {}\n  transition T26 from Root.Group1.Item0 on E26 external to Root.Group2.Item1 priority normal {}\n  transition T27 from Root.Group2.Item2 on E27 external to Root.Group0 priority normal {}\n  transition T28 from Root.Group3 on E28 external to Root.Group2.Item3 priority normal {}\n  transition T29 from Root.Group1.Item1 on E29 external to Root.Group0.Item4 priority normal {}\n}\n","FactoryCycle.dpp":"language dpp 1.0;\nmodel FactoryCycle {\n  var cycles: int = 0;\n  event GO;\n  event NEXT;\n  event BACK;\n  event STOP;\n  initial Factory;\n  state Factory {\n    initial Station;\n    state Station {\n      initial Loading;\n      state Loading {\n        initial Inner;\n        state Inner {\n          initial Idle;\n          state Idle {}\n          state Armed {}\n        }\n      }\n      state Processing {\n        initial Heat;\n        state Heat {}\n        state Cool {}\n      }\n    }\n    state Service {\n      initial Paused;\n      state Paused {}\n      state Ready {}\n    }\n  }\n  transition Arm from Factory.Station.Loading.Inner.Idle on GO external to Factory.Station.Loading.Inner.Armed priority normal {}\n  transition Begin from Factory.Station.Loading.Inner.Armed on NEXT external to Factory.Station.Processing priority normal {}\n  transition CoolDown from Factory.Station.Processing.Heat on NEXT external to Factory.Station.Processing.Cool priority normal {}\n  transition Abort from Factory.Station on STOP external to Factory.Service.Paused priority high {}\n  transition Resume from Factory.Service.Paused on BACK external to Factory.Station.Loading priority normal {}\n}\n","nested4.dpp":"language dpp 1.0;\nmodel FactoryCycle {\n  var cycles: int = 0;\n  event GO;\n  event NEXT;\n  event BACK;\n  event STOP;\n  initial Factory;\n  state Factory {\n    initial Station;\n    state Station {\n      initial Loading;\n      state Loading {\n        initial Idle;\n        state Idle {}\n        state Armed {}\n      }\n      state Processing {\n        initial Heat;\n        state Heat {}\n        state Cool {}\n      }\n    }\n    state Service {\n      initial Paused;\n      state Paused {}\n      state Ready {}\n    }\n  }\n  transition Arm from Factory.Station.Loading.Idle on GO external to Factory.Station.Loading.Armed priority normal {}\n  transition Begin from Factory.Station.Loading.Armed on NEXT external to Factory.Station.Processing priority normal {}\n  transition CoolDown from Factory.Station.Processing.Heat on NEXT external to Factory.Station.Processing.Cool priority normal {}\n  transition Abort from Factory.Station on STOP external to Factory.Service.Paused priority high {}\n  transition Resume from Factory.Service.Paused on BACK external to Factory.Station.Loading priority normal {}\n}\n","nested4.tests.json":"{\n \"format\":\"dpp-test-1\",\n \"cases\":[{\"id\":\"Nested transition path & compound ancestry\",\"operations\":[\n  {\"kind\":\"start\",\"inputs\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Station.Loading.Idle\"}},\n  {\"kind\":\"dispatch\",\"event\":\"GO\",\"arguments\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Station.Loading.Armed\"}},\n  {\"kind\":\"dispatch\",\"event\":\"NEXT\",\"arguments\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Station.Processing.Heat\"}},\n  {\"kind\":\"dispatch\",\"event\":\"NEXT\",\"arguments\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Station.Processing.Cool\"}},\n  {\"kind\":\"dispatch\",\"event\":\"STOP\",\"arguments\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Service.Paused\"}},\n  {\"kind\":\"dispatch\",\"event\":\"BACK\",\"arguments\":{},\"expect\":{\"code\":\"OK\",\"state\":\"Factory.Station.Loading.Idle\"}}\n ]}]\n}\n"};
if(typeof window!=='undefined')window.V53_SAMPLES=_v53_samples;if(typeof module!=='undefined'&&module.exports){module.exports=_v53;module.exports.V53_SAMPLES=_v53_samples;}})();
