'use strict';
const {DeliveryBacktrackMachine}=require('./v6-backtrack-machine.cjs');
const {remaining:advance,successors,pairTable,duplicateClasses,representatives}=require('./v6-delivery.cjs');

// Stateful dynamic backtracking for acyclic one-shot deliveries. A local
// diamond never licenses skipping the intermediate safety observation.
function exploreDpor(graph,start,options,predicate) {
  const {maxStates=1000,maxDepth=100,invariant,symmetry=false}=options;
  if (!Number.isSafeInteger(maxStates) || maxStates<1 ||
      !Number.isSafeInteger(maxDepth) || maxDepth<0) throw Error('INVALID_LIMIT');
  if (typeof symmetry!=='boolean') throw Error('INVALID_SYMMETRY');
  const machine=new DeliveryBacktrackMachine();
  machine.start();
  const ids=symmetry?null:duplicateClasses(graph,options.deliveries);
  const pairs=pairTable(graph,options.dynamicPairCache!==false);
  const visited=new Map(),stack=[],trace=[];
  let probed=0,states=0,transitions=0,diamonds=0,backtracks=0,subsumed=0,symmetric=0,limited=false;
  const report=(result,code)=>({result,code,states,transitions,probed,diamonds,backtracks,subsumed,symmetric,pairCacheHits:pairs.hits});
  function enter(state,pending,sleep) {
    const stateKey=graph.key(state);
    const key=JSON.stringify([stateKey,pending]);
    const previous=visited.get(key)??[];
    // Same pending set implies the same depth. A prior visit with fewer
    // sleeping operations has already covered every currently awake branch.
    if (previous.some(set=>set.every(i=>sleep.includes(i)))) { subsumed++; return; }
    if (states>=maxStates) return report('UNKNOWN','LIMIT');
    states++;
    visited.set(key,previous.filter(set=>!sleep.every(i=>set.includes(i))).concat([sleep]));
    if (!predicate(invariant,state)) return {...report('FAILS','INVARIANT_VIOLATION'),trace:trace.slice()};
    const blocked=graph.blocked?.(state,pending);
    if (blocked?.length) return {...report('FAILS','UNDELIVERABLE'),trace:trace.slice(),blocked};
    const ops=representatives(graph,graph.choices(state,pending),options,()=>symmetric++);
    const asleep=ops.filter(op=>sleep.includes(op.delivery));
    const remaining=ops.filter(op=>!sleep.includes(op.delivery));
    if (!remaining.length) return;
    if (trace.length>=maxDepth) { limited=true; return; }
    const after=successors(graph,state);
    // A broad first level can hide a one-step failure behind a deep
    // first subtree. Reuse these successors in the ordinary DFS. This
    // check can only supply a witness, never establish exhaustion.
    if (!trace.length && remaining.length>=8 && !graph.blocked) {
      for (const op of remaining.slice(0,Math.min(8,maxStates-1))) {
        probed++;
        const next=after(op);
        if (!predicate(invariant,next)) {
          advance(graph,state,pending,op,next);
          return {...report('FAILS','INVARIANT_VIOLATION'),states:states+probed,
            transitions:probed,trace:[op]};
        }
      }
    }
    stack.push({state,pending,asleep,after,independent:pairs.at(stateKey,ids,after,state,pending),
      choices:remaining.map(op=>({op,sleep:[]})),reverse:new Set()});
  }
  const initial=enter(start,graph.pending,[]);
  if (initial) return initial;
  while (stack.length) {
    const frame=stack.at(-1);
    const {choices,reverse,independent,after,pending}=frame;
    trace.length=stack.length-1;
    // A completed alternative can sleep in the next subtree only if both
    // orders commute HERE. Otherwise queue that reversal at this prefix.
    if (frame.last) {
      for (const choice of choices) {
        diamonds++;
        if (independent(frame.last,choice.op)) choice.sleep.push(frame.last.delivery);
        else reverse.add(choice);
      }
    }
    machine.dispatch('PICK',{conflict:reverse.size>0,ordinary:choices.length>reverse.size});
    const decision=machine.state;
    machine.dispatch('CONSUMED');
    if (decision==='Leave') { stack.pop(); continue; }
    let choice;
    if (decision==='Reverse') {
      choice=reverse.values().next().value;
      reverse.delete(choice);
      choices.splice(choices.indexOf(choice),1);
      backtracks++;
    } else if (decision==='Explore') choice=choices.shift();
    else throw Error('INVALID_BACKTRACK_PLAN');
    const {op,sleep}=choice;
    for (const other of frame.asleep) {
      diamonds++;
      if (independent(op,other)) sleep.push(other.delivery);
    }
    frame.last=op;
    trace.push(op);
    transitions++;
    const result=enter(after(op),advance(graph,frame.state,pending,op,after(op)),sleep);
    if (result) return result;
  }
  return limited?report('UNKNOWN','LIMIT'):report('EXHAUSTED','DELIVERY_BATCH');
}
module.exports={exploreDpor};
