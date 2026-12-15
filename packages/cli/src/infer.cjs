'use strict';

// Generate a finite alphabet from EventFrom, retaining the distinction between
// literal domains and samples of open types. Never silently truncate products.
function infer(program, checkFile, source, ts) {
  const checker = program.getTypeChecker();
  const sf = program.getSourceFile(checkFile) || program.getSourceFile(String(checkFile).replace(/\\/g, '/'));
  const aliases = sf.statements.filter(ts.isTypeAliasDeclaration);
  const typeOf = name => checker.getTypeFromTypeNode(aliases.find(a => a.name.text === name).type);
  const samples = new Set();
  const numbers = new Set([-1, 0, 1]);
  const strings = new Set(['', 'example']);
  const locations = [];
  function visit(n) {
    const dependency = ts.isImportDeclaration(n) && !n.moduleSpecifier.text.startsWith('.');
    const assignment = ts.isCallExpression(n) && n.expression.getText() === 'assign';
    if (dependency || assignment || (ts.isPropertyAssignment(n) &&
        ['invoke','guard','after','actions'].includes(n.name.getText()))) {
      const file = n.getSourceFile();
      const pos = file.getLineAndCharacterOfPosition(n.getStart());
      locations.push({ file: file.fileName, line: pos.line + 1, column: pos.character + 1,
        kind: dependency ? 'import' : assignment ? 'assign' : n.name.getText(),
        ...(dependency && { module: n.moduleSpecifier.text }) });
    }
    if (ts.isBinaryExpression(n) && ['>','<','>=','<=','===','!==','==','!='].includes(n.operatorToken.getText())) {
      for (const side of [n.left,n.right]) {
        if (ts.isStringLiteral(side)) strings.add(side.text);
        if (ts.isNumericLiteral(side) || (ts.isPrefixUnaryExpression(side) && ts.isNumericLiteral(side.operand))) {
          const value = Number(side.getText());
          for (const x of [value - 1, value, value + 1]) if (Number.isSafeInteger(x)) numbers.add(x);
        }
      }
    }
    ts.forEachChild(n, visit);
  }
  for (const file of program.getSourceFiles()) {
    if (!file.isDeclarationFile && file.fileName !== checkFile && !program.isSourceFileFromExternalLibrary(file)) visit(file);
  }
  const F = ts.TypeFlags;
  const max = 512;
  function bounded(n) {
    if (n > max) throw new Error('Event domain exceeds 512 candidates');
  }
  function tuples(t,name,depth) {
    const flags = t.target.elementFlags;
    if (flags.some(f => f & ts.ElementFlags.Variable)) {
      throw new Error('Open tuple domain: ' + name);
    }
    // Optional slots form a suffix, never a hole in the JSON array.
    const done = [];
    let rows = [[]];
    const types = checker.getTypeArguments(t);
    for (const [i,element] of types.entries()) {
      const optional = !!(flags[i] & ts.ElementFlags.Optional);
      if (optional) done.push(...rows);
      const choices = values(element,name+'['+i+']',depth+1);
      if (!optional && choices.includes(undefined)) throw new Error('Required undefined cannot be serialized');
      const domain = choices.filter(v => v !== undefined);
      bounded(done.length+rows.length*domain.length);
      rows = rows.flatMap(row => domain.map(v => [...row,v]));
    }
    return done.concat(rows);
  }
  function values(t, name, depth) {
    if (depth > 5) throw new Error('Nested or recursive event domain exceeds depth 5');
    if (t.flags & F.Never) return [];
    if (t.isUnion()) {
      const result=[];
      for (const part of t.types) {
        const add=values(part,name,depth);
        bounded(result.length+add.length);
        result.push(...add);
      }
      return result;
    }
    if (t.isLiteral() && ['number','string'].includes(typeof t.value)) {
      if (typeof t.value==='number' && !Number.isFinite(t.value)) throw new Error('Non-JSON numeric literal: '+name);
      return [t.value];
    }
    if (t.flags & F.BooleanLiteral) return [t.intrinsicName === 'true'];
    if (t.flags & F.Null) return [null];
    if (t.flags & F.Undefined) return [undefined];
    if (t.flags & (F.String | F.Number)) {
      if (name === 'event.type') throw new Error('Expected literal event types');
      samples.add(name);
      const choices=[...(t.flags & F.String ? strings : numbers)];
      bounded(choices.length);
      return choices;
    }
    if (checker.isTupleType(t)) return tuples(t,name,depth);
    const record = t.flags & F.Object || (t.isIntersection() && t.types.every(p=>p.flags & F.Object));
    if (!record || checker.isArrayType(t) || checker.getIndexInfosOfType(t).length ||
        t.getCallSignatures().length || t.getConstructSignatures().length || !t.getProperties().length) {
      throw new Error('Unsupported event field: ' + name);
    }
    let rows = [{}];
    for (const p of t.getProperties()) {
      const field = p.getName();
      if (field==='__proto__' || field.startsWith('__@')) throw new Error('Non-wire key: '+field);
      const domain = values(checker.getTypeOfSymbolAtLocation(p, p.valueDeclaration || aliases[0]),
        name + '.' + field, depth + 1);
      if (p.flags & ts.SymbolFlags.Optional) {
        if (!domain.includes(undefined)) domain.unshift(undefined);
      } else if (domain.includes(undefined)) throw new Error('Required undefined cannot be serialized');
      bounded(rows.length*domain.length);
      rows = rows.flatMap(row => domain.map(v => v===undefined ? row : {...row,[field]:v}));
    }
    return rows;
  }
  const events = values(typeOf('Events'), 'event', 0);
  if (!events.length || events.length > 512 || events.some(e => !e || typeof e.type !== 'string')) {
    throw new Error('Expected 1..512 typed event candidates');
  }
  const context = Object.fromEntries(typeOf('Context').getProperties().map(p =>
    [p.getName(), checker.typeToString(checker.getTypeOfSymbolAtLocation(p, p.valueDeclaration || aliases[0]))]));
  return { events, context, locations, sampledFields: [...samples], finite: !samples.size };
}

module.exports = { infer };
