'use strict';
// Optional Node entry point. Static analysis never imports the subject.
const ts=require('typescript');
const {eventParameters,parameters,checkedArgs}=require('./src/event-parameters.cjs');
function reject(node,code) {
  const file=node.getSourceFile();
  const p=file.getLineAndCharacterOfPosition(node.getStart(file));
  throw Object.assign(Error(code),{code,line:p.line+1,column:p.character+1});
}
function object(node,allowed) {
  if (!ts.isObjectLiteralExpression(node)) reject(node,'OBJECT_REQUIRED');
  const fields=Object.create(null);
  for (const prop of node.properties) {
    if (!ts.isPropertyAssignment(prop) || !(ts.isIdentifier(prop.name)||ts.isStringLiteral(prop.name)))
      reject(prop,'STATIC_PROPERTY_REQUIRED');
    const key=prop.name.text;
    if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(key) || key in Object.prototype ||
        Object.hasOwn(fields,key) || (allowed && !allowed.includes(key))) reject(prop,'INVALID_KEY');
    fields[key]=prop.initializer;
  }
  return fields;
}
function parse(source) {
  const file=ts.createSourceFile('model.ts',source,ts.ScriptTarget.Latest,true,ts.ScriptKind.TS);
  if (file.parseDiagnostics.length) {
    const p=file.getLineAndCharacterOfPosition(file.parseDiagnostics[0].start);
    throw Object.assign(Error('SYNTAX'),{code:'SYNTAX',line:p.line+1,column:p.character+1});
  }
  const [imp,m,i,extra]=file.statements;
  if (extra) reject(extra,'EXTRA_STATEMENT');
  if (!imp || !/^import\s*\{\s*createMachine\s*\}\s*from\s*(['"])xstate-v6\1;?$/.test(imp.getText()))
    reject(imp||file,'EXPECTED_IMPORT');
  function declaration(node,name) {
    if (!node || !ts.isVariableStatement(node) || node.modifiers?.length!==1 ||
        node.modifiers[0].kind!==ts.SyntaxKind.ExportKeyword ||
        !(node.declarationList.flags & ts.NodeFlags.Const) || node.declarationList.declarations.length!==1)
      reject(node||file,'EXPECTED_EXPORT');
    const d=node.declarationList.declarations[0];
    if (d.name.getText()!==name || !d.initializer) reject(d,'EXPECTED_'+name);
    return d.initializer;
  }
  const call=declaration(m,'machine');
  if (!ts.isCallExpression(call) || call.expression.getText()!=='createMachine' || call.arguments.length!==1)
    reject(call,'EXPECTED_MACHINE');
  const config=object(call.arguments[0],['id','initial','context','states']);
  for (const k of ['initial','context','states']) if (!config[k]) reject(call,'MISSING_'+k);
  return {config,invariant:declaration(i,'invariant')};
}
module.exports={parse};

function unwrap(n) {
  while (ts.isParenthesizedExpression(n)) n=n.expression;
  return n;
}
function pure(fn) {
  if (!ts.isArrowFunction(fn) || fn.modifiers?.length || fn.parameters.length!==1) reject(fn,'EXPECTED_ARROW');
  const param=fn.parameters[0];
  const withEvent=/^\{\s*(?:context\s*,\s*event|event\s*,\s*context)\s*\}$/.test(param.name.getText());
  if (param.initializer || param.dotDotDotToken || !withEvent && !/^\{\s*context\s*\}$/.test(param.name.getText()))
    reject(param,'EXPECTED_CONTEXT');
  function visit(n) {
    if (ts.isParenthesizedExpression(n)) return visit(n.expression);
    if (ts.isIdentifier(n) || ts.isStringLiteral(n) || ts.isNumericLiteral(n) ||
        n.kind===ts.SyntaxKind.TrueKeyword || n.kind===ts.SyntaxKind.FalseKeyword) return;
    if (ts.isPropertyAccessExpression(n) && (n.expression.getText()==='context'||withEvent && n.expression.getText()==='event') && !n.questionDotToken) return;
    if (ts.isBinaryExpression(n) && ['+','-','<','<=','>','>=','===','!==','&&','||'].includes(n.operatorToken.getText())) {
      visit(n.left); visit(n.right); return;
    }
    if (ts.isPrefixUnaryExpression(n) && [ts.SyntaxKind.MinusToken,ts.SyntaxKind.ExclamationToken].includes(n.operator))
      return visit(n.operand);
    if (ts.isConditionalExpression(n)) {
      visit(n.condition); visit(n.whenTrue); visit(n.whenFalse); return;
    }
    if (ts.isObjectLiteralExpression(n)) return Object.values(object(n)).forEach(visit);
    if (ts.isBlock(n)) return n.statements.forEach(visit);
    if (ts.isReturnStatement(n) && n.expression) return visit(n.expression);
    if (ts.isIfStatement(n)) {
      visit(n.expression); visit(n.thenStatement);
      if (n.elseStatement) visit(n.elseStatement);
      return;
    }
    if (ts.isVariableStatement(n) && !n.modifiers && n.declarationList.flags===ts.NodeFlags.Const) {
      for (const d of n.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer) reject(d,'INVALID_LOCAL');
        visit(d.initializer);
      }
      return;
    }
    reject(n,'UNSUPPORTED_EFFECT_OR_SYNTAX');
  }
  visit(fn.body);
  return fn.body;
}
module.exports.checkSyntax=source=>{
  const {config,invariant}=parse(source);
  pure(invariant);
  for (const state of Object.values(object(config.states))) {
    const {on}=object(state,['on']);
    if (on) Object.values(object(on)).forEach(pure);
  }
};

// Enumerate terminating paths. Restrict locals to an initial const prefix
// so a branch cannot leak bindings or cross a temporal dead zone.
function flow(fn) {
  const body=pure(fn),paths=[],locals=[];
  const list=ts.isBlock(body)?Array.from(body.statements):[];
  while (list.length && ts.isVariableStatement(list[0]))
    locals.push(...list.shift().declarationList.declarations);
  function finish(value,conditions) {
    if (paths.length>=128) reject(value,'PATH_LIMIT');
    paths.push({conditions,value:unwrap(value)});
  }
  function walk(stmts,conditions) {
    if (!stmts.length) reject(body,'MISSING_RETURN');
    const [s,...rest]=stmts;
    if (ts.isBlock(s)) return walk([...s.statements,...rest],conditions);
    if (ts.isReturnStatement(s)) {
      if (rest.length) reject(rest[0],'UNREACHABLE_CODE');
      return finish(s.expression,conditions);
    }
    if (!ts.isIfStatement(s)) reject(s,'UNSUPPORTED_FLOW');
    const branch=arm=>returns(arm)?[arm]:[arm,...rest];
    walk(branch(s.thenStatement),conditions.concat([[s.expression,true]]));
    const alt=s.elseStatement;
    walk(alt?branch(alt):rest,conditions.concat([[s.expression,false]]));
  }
  function returns(s) {
    return ts.isReturnStatement(s) || (ts.isBlock(s) && s.statements.some(returns)) ||
      (ts.isIfStatement(s) && s.elseStatement && returns(s.thenStatement) && returns(s.elseStatement));
  }
  if (ts.isBlock(body)) walk(list,[]);
  else finish(body,[]);
  return {locals,paths};
}
function analyze(source) {
  const {config,invariant}=parse(source);
  const states=object(config.states), handlers=[];
  if (!ts.isStringLiteral(config.initial) || !Object.hasOwn(states,config.initial.text))
    reject(config.initial,'INVALID_INITIAL');
  if (config.id && (!ts.isStringLiteral(config.id)||!/^[A-Za-z][A-Za-z0-9_]*$/.test(config.id.text)))
    reject(config.id,'INVALID_ID');
  for (const [from,state] of Object.entries(states)) {
    const {on}=object(state,['on']);
    if (on) for (const [event,fn] of Object.entries(object(on)))
      handlers.push({from,event,...flow(fn)});
  }
  return {config,states,handlers,invariant:flow(invariant)};
}
module.exports.analyze=analyze;

function integer(n) {
  n=unwrap(n);
  if (ts.isPrefixUnaryExpression(n) && n.operator===ts.SyntaxKind.MinusToken) return -integer(n.operand);
  if (!ts.isNumericLiteral(n) || !/^(0|[1-9][0-9]*)$/.test(n.getText()) ||
      !Number.isSafeInteger(Number(n.text))) reject(n,'EXPECTED_SAFE_INTEGER');
  return Number(n.text);
}
function ssa(source,options={}) {
  const {handlers,invariant,states,config}=analyze(source);
  const fields=object(config.context),keys=Object.keys(fields);
  const initial=Object.fromEntries(keys.map(k=>[k,integer(fields[k])]));
  const schemas=eventParameters(options.eventParameters,new Set(handlers.map(h=>h.event)),
    new Set(keys.flatMap(k=>['tmp_'+k,'v_'+k])));
  const operations=[];
  function emit(op,type,args,value,node) {
    const id=operations.length;
    if (id>=1000) reject(node,'SSA_LIMIT');
    operations.push({op,type,args,value,line:node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).line+1});
    return id;
  }
  const inputs=new Map(keys.map(k=>[k,emit('read','int',[],k,fields[k])]));
  function convert({locals,paths,event},property) {
    const env=new Map();
    function expr(node,expected) {
      const n=unwrap(node);
      let id;
      if (ts.isIdentifier(n)) {
        if (!env.has(n.text)) reject(n,'UNBOUND_LOCAL');
        id=env.get(n.text);
      } else if (ts.isPropertyAccessExpression(n)) {
        if (n.expression.getText()==='event') {
          if (property || !schemas.get(event)?.has(n.name.text)) reject(n,'UNDECLARED_EVENT_PARAMETER');
          id=emit('parameter','int',[],n.name.text,n);
        } else {
          if (!inputs.has(n.name.text)) reject(n,'UNKNOWN_FIELD');
          id=inputs.get(n.name.text);
        }
      } else if (ts.isNumericLiteral(n)) id=emit('literal','int',[],integer(n),n);
      else if ([ts.SyntaxKind.TrueKeyword,ts.SyntaxKind.FalseKeyword].includes(n.kind))
        id=emit('literal','bool',[],n.kind===ts.SyntaxKind.TrueKeyword,n);
      else if (ts.isPrefixUnaryExpression(n)) {
        const neg=n.operator===ts.SyntaxKind.MinusToken, type=neg?'int':'bool';
        id=emit(neg?'-':'!',type,[expr(n.operand,type)],null,n);
      } else if (ts.isBinaryExpression(n)) {
        const op=n.operatorToken.getText(),type=['&&','||'].includes(op)?'bool':'int';
        id=emit(op,['+','-'].includes(op)?'int':'bool',[expr(n.left,type),expr(n.right,type)],null,n);
      } else if (ts.isConditionalExpression(n)) {
        const cond=expr(n.condition,'bool'),a=expr(n.whenTrue),type=operations[a].type;
        id=emit('ite',type,[cond,a,expr(n.whenFalse,type)],null,n);
      } else reject(n,'INVALID_EXPRESSION');
      if (expected && operations[id].type!==expected) reject(n,'TYPE_MISMATCH');
      return id;
    }
    for (const d of locals) {
      if (d.name.text==='context'||d.name.text==='event'||env.has(d.name.text)) reject(d,'SHADOWED_LOCAL');
      env.set(d.name.text,expr(d.initializer));
    }
    return paths.map(({conditions,value})=>{
      const eager=[...env.values()];
      const when=conditions.map(([n,yes])=>[expr(n,'bool'),yes]);
      if (property) return {eager,when,assert:expr(value,'bool')};
      const {target,context}=object(value,['target','context']);
      if (target && (!ts.isStringLiteral(target)||!Object.hasOwn(states,target.text))) reject(target,'INVALID_TARGET');
      const writes=context?object(context,keys):null;
      if (writes && Object.keys(writes).length!==keys.length) reject(context,'INCOMPLETE_UPDATE');
      return {eager,when,target:target?.text,writes:keys.map(k=>writes?expr(writes[k],'int'):inputs.get(k))};
    });
  }
  const edges=handlers.flatMap(h=>convert(h,false).map(path=>({...path,from:h.from,event:h.event})));
  return {name:config.id?.text||'Machine',start:config.initial.text,states:Object.keys(states),
    keys,initial,operations,edges,schemas,properties:convert(invariant,true)};
}
module.exports.ssa=ssa;

// Use the shared encoder's typed expression AST, never interpolate source
// into SMT-LIB. Cap expansion of shared SSA subexpressions.
const literal=(value,literalType='int')=>({kind:'Literal',literalType,value:String(value)});
const read=name=>({kind:'NameExpression',parts:[name]});
const unary=(operator,operand)=>({kind:'UnaryExpression',operator,operand});
const binary=(operator,left,right)=>({kind:'BinaryExpression',operator,left,right});
const and=xs=>xs.reduce((l,r)=>binary('AND',l,r),literal(true,'bool'));
function expressions(program) {
  const nodes=[],sizes=[];
  const operators={'===':'==','!==':'!=','&&':'AND','||':'OR','!':'NOT'};
  for (const {op,type,value,args,line} of program.operations) {
    const size=1+args.reduce((sum,id)=>sum+sizes[id],0);
    if (size>1024) throw Object.assign(Error('EXPRESSION_LIMIT'),{line});
    sizes.push(size);
    const [a,b,c]=args.map(i=>nodes[i]);
    const operator=operators[op]||op;
    nodes.push(op==='literal'?literal(value,type):op==='read'?read('v_'+value):op==='parameter'?read(value):
      op==='ite'?{kind:'ConditionalExpression',test:a,consequent:b,alternate:c}:
      args.length===1?unary(operator,a):binary(operator,a,b));
  }
  return nodes;
}
module.exports.expressions=source=>expressions(ssa(source));

function modelOf(p) {
  const nodes=expressions(p);
  // Const initializers run even when no later expression reads them.
  // Force evaluation before any short circuit in the path conditions.
  const guard=path=>and([
    ...path.eager.map(id=>p.operations[id].type==='int'
      ? binary('==',nodes[id],nodes[id]) : binary('OR',nodes[id],literal(true,'bool'))),
    ...path.when.map(([id,yes])=>yes?nodes[id]:unary('NOT',nodes[id]))
  ]);
  const invariant=and(p.properties.map(path=>binary('OR',unary('NOT',guard(path)),nodes[path.assert])));
  const variable=(name,value)=>({name,storage:'var',type:'int',initial:{type:'int',value}});
  const assign=(target,expression)=>({kind:'AssignmentStatement',target,expression});
  const values=p.keys.flatMap(k=>[variable('v_'+k,p.initial[k]),variable('tmp_'+k,0)]);
  const states=p.states.map(name=>({name,parent:null,leaf:true,initialChild:null,entry:null,exit:null,invariant}));
  const events=Array.from(new Set(p.edges.map(e=>e.event)),name=>({name,parameters:parameters(p.schemas.get(name))}));
  const transitions=p.edges.map((e,i)=>({
    id:'T'+i,source:e.from,sourceKind:'state',trigger:e.event,triggerKind:'event',
    kind:e.target?'external':'internal',target:e.target||null,rank:[1,1,1],guard:guard(e),
    action:{kind:'Block',statements:[
      ...p.keys.map((k,j)=>assign('tmp_'+k,nodes[e.writes[j]])),
      ...p.keys.map(k=>assign('v_'+k,read('tmp_'+k)))
    ]}
  }));
  return {name:p.name,initial:p.start,values,states,events,transitions,enums:[],timers:[],
    limits:{microsteps:64,evaluations:100000}};
}
module.exports.compile=(source,options)=>modelOf(ssa(source,options));

const core=require('@stateprove/core');
function run(model,timeoutMs) {
  if (!Number.isSafeInteger(timeoutMs) || timeoutMs<1) throw Error('INVALID_TIMEOUT');
  return core.prove(model,core.createIRStepEngineFactory(model),{timeoutMs});
}
function unknown(err) {
  return {result:'UNKNOWN',code:err.code||'UNSUPPORTED',reason:err.message,line:err.line,column:err.column};
}
// Mathematical result kept separate from the JS verdict.
module.exports.proveMath=(source,{timeoutMs=5000,eventParameters}={})=>{
  try {
    const report=run(module.exports.compile(source,{eventParameters}),timeoutMs);
    return {...report,domain:'mathematical-integers'};
  } catch (e) { return unknown(e); }
};

// JS verdict requires both the unbounded invariant and the separate
// arithmetic-node overflow proof from the common engine.
module.exports.prove=(source,{timeoutMs=5000,eventParameters}={})=>{
  try {
    const model=module.exports.compile(source,{eventParameters});
    if (!Number.isSafeInteger(timeoutMs) || timeoutMs<1) throw Error('INVALID_TIMEOUT');
    const budgetMs=Math.min(100,Math.floor(timeoutMs/10));
    if (budgetMs) {
      const short=core.probeConcrete(model,core.createIRStepEngineFactory(model),{budgetMs});
      if (short.result==='FAILS' && ['EVAL_OVERFLOW','INVARIANT_VIOLATION'].includes(short.code)) return short;
    }
    const end=Date.now()+timeoutMs-budgetMs;
    const report=require('./src/integer-report.cjs').integerReport(model,run(model,timeoutMs-budgetMs),{},end);
    if (report.result==='PROVED' && (report.overflow?.result!=='NONE' ||
        !report.overflow.expressions?.startsWith('checked:')))
      return {result:'UNKNOWN',code:'UNPROVEN_INTEGER_SAFETY',overflow:report.overflow};
    if (report.result==='FAILS' && !['EVAL_OVERFLOW','INVARIANT_VIOLATION'].includes(report.code))
      return {result:'UNKNOWN',code:'UNCONFIRMED_FAILURE'};
    return report;
  } catch (err) { return unknown(err); }
};

// Explicit opt-in only. Transpiled JavaScript runs with the caller's
// privileges. The import mapping fixes the XState runtime, not a sandbox.
module.exports.replayTrusted=(source,runtime,report,options={})=>{
  let actor;
  try {
    if (!report.replay && report.confirmation?.reason==='REPLAY_LIMIT')
      return {confirmed:false,mode:'ACTOR',reason:'REPLAY_LIMIT'};
    const steps=report.replay;
    if (report.result!=='FAILS' || !['INVARIANT_VIOLATION','EVAL_OVERFLOW'].includes(report.code) ||
        !Array.isArray(steps) || !steps.length || steps.length>10000) throw Error('INVALID_TRACE');
    const p=ssa(source,options),model=modelOf(p);
    const session=core.createIRStepEngineFactory(model).createSession();
    const js=ts.transpileModule(source,{compilerOptions:{
      target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS
    }}).outputText;
    const subject={};
    new Function('exports','require',js)(subject,name=>{
      if (name!=='xstate-v6') throw Error('UNSUPPORTED_IMPORT');
      return runtime;
    });
    actor=runtime.createActor(subject.machine);
    let error;
    actor.subscribe({error:e=>{error=e;}});
    for (const [i,step] of steps.entries()) {
      if (i===0 ? step.op!=='start' : step.op!=='dispatch' ||
          !model.events.some(e=>e.name===step.event)) throw Error('INVALID_STEP');
      const fields=i?p.schemas.get(step.event):undefined;
      const args=checkedArgs(step.args??{},fields);
      if (Object.keys(step.inputs||{}).length) throw Error('INVALID_ARGUMENTS');
      const result=i?session.dispatch(step.event,args):session.start();
      const last=i===steps.length-1;
      if (result.code!==(last?report.code:'OK') || step.code!==result.code) throw Error('VERDICT_MISMATCH');
      if (i) actor.send({...args,type:step.event});
      else actor.start();
      if (error) throw error;
      const live=actor.getSnapshot();
      const unsafe=p.keys.some(k=>!Number.isSafeInteger(live.context[k]));
      if (last) {
        if (report.code==='EVAL_OVERFLOW' ? !unsafe : unsafe || subject.invariant(live)!==false)
          throw Error('NOT_OBSERVABLE_ON_ACTOR');
        return {confirmed:true,mode:'ACTOR',step:i,state:live.value,context:live.context};
      }
      const ir=session.snapshot();
      if (unsafe || ir.state!==live.value || subject.invariant(live)!==true ||
          p.keys.some(k=>live.context[k]!==ir.variables['v_'+k])) throw Error('STATE_MISMATCH');
    }
  } catch (err) { return {confirmed:false,reason:err.message}; }
  finally { actor?.stop(); }
};
