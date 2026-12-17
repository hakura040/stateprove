'use strict';
const { parse } = require('acorn');

function reject(node) {
  throw new Error('Unsupported XState callback syntax: ' + (node?.type || 'empty return'));
}

// Never execute user code. Resolve context only from the first XState argument.
function readCallback(fn) {
  const source = typeof fn === 'function' ? Function.prototype.toString.call(fn) : fn;
  function expression(text) {
    const program = parse('(' + text + '\n)', { ecmaVersion: 2022 });
    if (program.body.length !== 1) reject(program);
    return program.body[0].expression;
  }
  let f;
  try { f = expression(source); }
  catch (e) {
    // Function#toString on an object method omits the function keyword.
    if (!(e instanceof SyntaxError)) throw e;
    const obj = expression('{' + source + '\n}');
    const method = obj.properties?.[0];
    if (obj.type !== 'ObjectExpression' || obj.properties.length !== 1 ||
        !method.method || method.computed || method.kind !== 'init') reject(obj);
    f = method.value;
  }
  if (!['ArrowFunctionExpression','FunctionExpression'].includes(f?.type)
      || f.async || f.generator) reject(f);
  let binding, eventBinding;
  for (const [i, param] of f.params.entries()) {
    if (param.type === 'Identifier') continue;
    if (param.type !== 'ObjectPattern' || i !== 0) reject(param);
    for (const p of param.properties) {
      if (p.computed || p.key?.type !== 'Identifier' || p.value?.type !== 'Identifier') reject(p);
      if (p.key.name === 'event') eventBinding = p.value.name;
      if (p.key.name === 'context') binding = p.value.name;
    }
  }
  let body = f.body;
  if (body.type === 'BlockStatement') {
    if (body.body.length !== 1 || body.body[0].type !== 'ReturnStatement') reject(body);
    body = body.body[0].argument;
  }
  const isContext = n => binding !== undefined && n.type === 'Identifier' && n.name === binding;
  const isEvent = n => eventBinding !== undefined && n.type === 'Identifier' && n.name === eventBinding;
  return { body, isContext, isEvent };
}

const operators = new Map([
  ...['+', '-', '*', '/', '%', '<', '>', '<=', '>='].map(op => [op,op]),
  ['===','=='], ['!==','!='], ['&&','AND'], ['||','OR']
]);

function lower(node, isContext, isEvent, fields) {
  const visit = n => lower(n, isContext, isEvent, fields);
  switch (node?.type) {
    case 'Literal': {
      const value = node.value;
      const literalType = typeof value === 'boolean' ? 'bool' : typeof value === 'string' ? 'string'
        : Number.isFinite(value) ? (Number.isInteger(value) ? 'int' : 'real') : null;
      if (literalType) return { kind: 'Literal', literalType, value };
      break;
    }
    case 'MemberExpression':
      if (!node.computed && node.property.type === 'Identifier' && ((isContext(node.object) && !fields?.has(node.property.name)) ||
          (isEvent(node.object) && fields?.has(node.property.name))))
        return { kind: 'NameExpression', parts: [node.property.name] };
      break;
    case 'UnaryExpression':
      if (['!','-'].includes(node.operator))
        return { kind: node.type, operator: node.operator === '!' ? 'NOT' : '-', operand: visit(node.argument) };
      break;
    case 'LogicalExpression':
    case 'BinaryExpression':
      if (operators.has(node.operator)) return { kind: 'BinaryExpression', operator: operators.get(node.operator),
        left: visit(node.left), right: visit(node.right) };
      break;
    case 'ConditionalExpression':
      return { kind: node.type, test: visit(node.test), consequent: visit(node.consequent), alternate: visit(node.alternate) };
  }
  reject(node);
}

function callbackExpr(fn, fields) {
  const { body, isContext, isEvent } = readCallback(fn);
  return lower(body, isContext, isEvent, fields);
}

function callbackAssignment(fn, fields) {
  const { body, isContext, isEvent } = readCallback(fn);
  if (body?.type !== 'ObjectExpression') reject(body);
  const updates = Object.create(null);
  for (const [i, p] of body.properties.entries()) {
    if (i === 0 && p.type === 'SpreadElement' && isContext(p.argument)) continue;
    if (p.type !== 'Property' || p.computed || p.method || p.kind !== 'init') reject(p);
    const name = p.key.type === 'Identifier' ? p.key.name : p.key.value;
    if (typeof name !== 'string' || name === '__proto__' || Object.hasOwn(updates,name)) reject(p);
    updates[name] = lower(p.value, isContext, isEvent, fields);
  }
  return updates;
}

module.exports = { callbackExpr, callbackAssignment };
