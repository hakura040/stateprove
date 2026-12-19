'use strict';
// Recursive-descent parser for declarative string expressions. JS functions use callback-ast.cjs.
// Produces Stateprove TransitionSystemIR ExprAst nodes.

function tokenize(src) {
  const tokens = [];
  let i = 0;
  while (i < src.length) {
    const ch = src[i];
    if (/\s/.test(ch)) { i++; continue; }
    const two = src.slice(i, i + 2);
    const three = src.slice(i, i + 3);
    if (three === '===' || three === '!==') { tokens.push({ type: 'op', value: three === '===' ? '==' : '!=' }); i += 3; continue; }
    if (['&&', '||', '==', '!=', '<=', '>='].includes(two)) { tokens.push({ type: 'op', value: two }); i += 2; continue; }
    if ('+-*/%<>!'.includes(ch)) { tokens.push({ type: 'op', value: ch }); i++; continue; }
    if ('(),.?:'.includes(ch)) { tokens.push({ type: ch, value: ch }); i++; continue; }
    if (ch === '"' || ch === "'") {
      const q = ch;
      let j = i + 1, val = '';
      while (j < src.length && src[j] !== q) {
        if (src[j] === '\\' && j + 1 < src.length) {
          const esc = src[j + 1];
          if (esc === 'x' || esc === 'u') {
            const digits = esc === 'x' ? 2 : 4;
            const hex = src.slice(j + 2, j + 2 + digits);
            if (hex.length !== digits || !/^[0-9a-f]+$/i.test(hex)) throw Error('Unsupported string escape');
            val += String.fromCharCode(parseInt(hex,16));
            j += 2 + digits;
            continue;
          }
          if (!['n','t','r',"'",'"',String.fromCharCode(92)].includes(esc)) throw Error('Unsupported string escape');
          val += esc === 'n' ? '\n' : esc === 't' ? '\t' : esc === 'r' ? '\r' : esc;
          j += 2;
        } else {
          val += src[j++];
        }
      }
      if (j >= src.length) throw new Error('Unterminated string literal');
      tokens.push({ type: 'string', value: val });
      i = j + 1;
      continue;
    }
    if (/[0-9]/.test(ch)) {
      let j = i;
      while (j < src.length && /[0-9.]/.test(src[j])) j++;
      const raw = src.slice(i, j);
      // a number of JavaScript: one point at most, a digit after it (before: 1.2.3 and 1. became the literal NaN)
      if (!/^\d+(?:\.\d+)?$/.test(raw)) throw new Error('Unsupported number literal: ' + raw);
      tokens.push({ type: raw.includes('.') ? 'real' : 'int', value: raw });
      i = j;
      continue;
    }
    if (/[A-Za-z_$]/.test(ch)) {
      let j = i;
      while (j < src.length && /[A-Za-z0-9_$]/.test(src[j])) j++;
      const word = src.slice(i, j);
      if (word === 'true' || word === 'false') tokens.push({ type: 'bool', value: word === 'true' });
      else if (word === 'AND' || word === 'OR' || word === 'XOR' || word === 'NOT') tokens.push({ type: 'op', value: word });
      else tokens.push({ type: 'id', value: word });
      i = j;
      continue;
    }
    throw new Error('Unsupported token in expression: ' + src.slice(i, i + 12));
  }
  return tokens;
}

function parseExpr(src, fields) {
  const tokens = tokenize(String(src).trim());
  let pos = 0;
  const peek = () => tokens[pos] || null;
  const next = () => tokens[pos++];

  function parseConditional() {
    const test = parseOr();
    if (peek() && peek().type === '?') {
      next();
      const consequent = parseConditional();
      if (!peek() || peek().type !== ':') throw new Error('Expected : in ternary expression');
      next();
      const alternate = parseConditional();
      return { kind: 'ConditionalExpression', test, consequent, alternate };
    }
    return test;
  }

  function parseOr() {
    let left = parseAnd();
    while (peek() && peek().type === 'op' && (peek().value === '||' || peek().value === 'OR')) {
      next();
      left = { kind: 'BinaryExpression', operator: 'OR', left, right: parseAnd() };
    }
    return left;
  }

  function parseAnd() {
    let left = parseEq();
    while (peek() && peek().type === 'op' && (peek().value === '&&' || peek().value === 'AND')) {
      next();
      left = { kind: 'BinaryExpression', operator: 'AND', left, right: parseEq() };
    }
    return left;
  }

  function parseEq() {
    let left = parseRel();
    while (peek() && peek().type === 'op' && (peek().value === '==' || peek().value === '!=')) {
      const op = next().value;
      left = { kind: 'BinaryExpression', operator: op, left, right: parseRel() };
    }
    return left;
  }

  function parseRel() {
    let left = parseAdd();
    while (peek() && peek().type === 'op' && ['<', '<=', '>', '>='].includes(peek().value)) {
      const op = next().value;
      left = { kind: 'BinaryExpression', operator: op, left, right: parseAdd() };
    }
    return left;
  }

  function parseAdd() {
    let left = parseMul();
    while (peek() && peek().type === 'op' && (peek().value === '+' || peek().value === '-')) {
      const op = next().value;
      left = { kind: 'BinaryExpression', operator: op, left, right: parseMul() };
    }
    return left;
  }

  function parseMul() {
    let left = parseUnary();
    while (peek() && peek().type === 'op' && ['*', '/', '%'].includes(peek().value)) {
      const op = next().value;
      left = { kind: 'BinaryExpression', operator: op, left, right: parseUnary() };
    }
    return left;
  }

  function parseUnary() {
    if (peek() && peek().type === 'op' && (peek().value === '!' || peek().value === 'NOT')) {
      next();
      return { kind: 'UnaryExpression', operator: 'NOT', operand: parseUnary() };
    }
    if (peek() && peek().type === 'op' && peek().value === '-') {
      next();
      return { kind: 'UnaryExpression', operator: '-', operand: parseUnary() };
    }
    return parsePrimary();
  }

  function parsePrimary() {
    const t = peek();
    if (!t) throw new Error('Unexpected end of expression');
    if (t.type === '(') {
      next();
      const e = parseConditional();
      if (!peek() || peek().type !== ')') throw new Error('Expected )');
      next();
      return e;
    }
    if (t.type === 'int') { next(); return { kind: 'Literal', literalType: 'int', value: Number(t.value) }; }
    if (t.type === 'real') { next(); return { kind: 'Literal', literalType: 'real', value: Number(t.value) }; }
    if (t.type === 'bool') { next(); return { kind: 'Literal', literalType: 'bool', value: t.value }; }
    if (t.type === 'string') { next(); return { kind: 'Literal', literalType: 'string', value: t.value }; }
    if (t.type === 'id') {
      next();
      if (peek() && peek().type === '(') {
        next();
        const args = [];
        if (peek() && peek().type !== ')') {
          args.push(parseOr());
          while (peek() && peek().type === ',') { next(); args.push(parseOr()); }
        }
        if (!peek() || peek().type !== ')') throw new Error('Expected ) after arguments');
        next();
        if (t.value === 'min' || t.value === 'max') {
          return { kind: 'CallExpression', callee: t.value, args };
        }
        throw new Error('Unsupported function call: ' + t.value);
      }
      // Handle context.foo or event.bar or Math.min/max
      if (peek() && peek().type === '.') {
        next();
        const field = next();
        if (!field || field.type !== 'id') throw new Error('Expected property name after .');
        if (t.value === 'Math' && (field.value === 'min' || field.value === 'max') && peek() && peek().type === '(') {
          next();
          const args = [parseOr()];
          while (peek() && peek().type === ',') { next(); args.push(parseOr()); }
          if (!peek() || peek().type !== ')') throw new Error('Expected )');
          next();
          return { kind: 'CallExpression', callee: field.value, args };
        }
        if (t.value === 'context' || t.value === 'ctx') {
          if (fields?.has(field.value)) throw Error('Undeclared context field');
          return { kind: 'NameExpression', parts: [field.value] };
        }
        if (t.value === 'event') {
          if (fields?.has(field.value)) return { kind:'NameExpression', parts:[field.value] };
          throw new Error('Event payload property event.' + field.value + ' is not supported in static verification');
        }
        throw new Error('Unsupported member access: ' + t.value + '.' + field.value);
      }
      return { kind: 'NameExpression', parts: [t.value] };
    }
    throw new Error('Unexpected token: ' + JSON.stringify(t));
  }

  const ast = parseConditional();
  if (pos < tokens.length) throw new Error('Unexpected trailing token: ' + JSON.stringify(tokens[pos]));
  return ast;
}

module.exports = { parseExpr };
