'use strict';
// Construct a closed population. Arbitrary XState actions, actor references
// and predicates over concrete identities cannot be assumed equivariant.
const {dataKey}=require('./src/data-key.cjs');
function fields(obj,allowed) {
  if (!obj || Object.getPrototypeOf(obj)!==Object.prototype ||
      Reflect.ownKeys(obj).some(k=>!allowed.includes(k) ||
        !('value' in Object.getOwnPropertyDescriptor(obj,k)))) throw Error('UNSUPPORTED_REPLICA_CONFIG');
}
function name(s) {
  if (typeof s!=='string' || !/^[a-zA-Z][a-zA-Z0-9_]*$/.test(s) || s in Object.prototype)
    throw Error('INVALID_REPLICA_NAME');
}
function freeze(value) {
  if (value && typeof value==='object') { Object.values(value).forEach(freeze); Object.freeze(value); }
  return value;
}
// Store the keys of user data in one fixed order. Two histories that differ
// only in insertion order then hold the same value, also for a callback.
const tidy=value=>Array.isArray(value)?value.map(tidy):value && typeof value==='object'?
  Object.fromEntries(Object.keys(value).sort().map(k=>[k,tidy(value[k])])):value;
const same=(a,b)=>JSON.stringify(dataKey(a))===JSON.stringify(dataKey(b));
const view=context=>freeze(structuredClone(context));
// Call twice on separate frozen copies: a callback that keeps hidden state
// or reads the clock would break the quotient. Results stay data.
function twice(fn,context,event,error) {
  const input=()=>freeze(structuredClone(event));
  const a=fn(view(context),input()), b=fn(view(context),input());
  if (!same(a,b)) throw Error(error);
  return tidy(a);
}
// The transition table of one child. The search uses this copy, so later
// changes to the input have no effect. Every callback receives the child's
// own data and the event type, never a name, an index or another child.
function behaviour(child,count) {
  fields(child,['initial','states','context']);
  const {initial,states,context}=child,own=context!==undefined;
  name(initial);
  const record=obj=>{ fields(obj,Object.keys(obj)); return Object.entries(obj); };
  if (!states || Object.getPrototypeOf(states)!==Object.prototype || !Object.hasOwn(states,initial))
    throw Error('INVALID_REPLICA_STATES');
  // One record shared by all children, or an array with one per child.
  if (own) dataKey(context);
  const contexts=own?(Array.isArray(context)?context:Array(count).fill(context)):[];
  if (own) {
    if (contexts.length!==count || contexts.some(c=>!c || typeof c!=='object' || Array.isArray(c)))
      throw Error('INVALID_CHILD_CONTEXT');
  }
  const table={};
  for (const [id,state] of record(states)) {
    name(id);
    fields(state,['on']);
    table[id]={};
    if (!Object.hasOwn(state,'on')) continue;
    if (!state.on || Object.getPrototypeOf(state.on)!==Object.prototype) throw Error('INVALID_REPLICA_EVENTS');
    for (const [type,value] of record(state.on)) {
      name(type);
      const list=Array.isArray(value)?[...value]:[value];
      if (!list.length || list.length>64) throw Error('INVALID_REPLICA_EVENTS');
      table[id][type]=list.map(edge=>{
        fields(edge,['target','send','guard','update','data']);
        name(edge.target);
        if (!Object.hasOwn(states,edge.target)) throw Error('INVALID_REPLICA_TARGET');
        const calls=[edge.guard,edge.update,edge.data].filter(fn=>fn!==undefined);
        if (calls.some(fn=>typeof fn!=='function')) throw Error('INVALID_CHILD_CALLBACK');
        if (calls.length && !own) throw Error('CHILD_CONTEXT_REQUIRED');
        if (edge.data && edge.send===undefined) throw Error('DATA_REQUIRES_SEND');
        return {...edge};
      });
      // A later edge can be reached only if every earlier one has a guard.
      if (table[id][type].slice(0,-1).some(edge=>!edge.guard)) throw Error('UNREACHABLE_CHILD_EDGE');
    }
  }
  // The first edge whose guard holds. All callbacks read the data before
  // the update. No edge means that the input has no effect.
  function step(state,data,type) {
    const event={type},call=(fn,error='IMPURE_CHILD')=>twice(fn,data,event,error);
    const edge=table[state][type]?.find(({guard})=>{
      const holds=!guard || call(guard);
      if (typeof holds!=='boolean') throw Error('INVALID_GUARD_RESULT');
      return holds;
    });
    if (!edge) return;
    const next=edge.update?call(edge.update):data;
    if (own && (!next || typeof next!=='object' || Array.isArray(next))) throw Error('INVALID_CHILD_CONTEXT');
    return {target:edge.target,send:edge.send,data:next,...(edge.data?{payload:call(edge.data)}:{})};
  }
  return {initial,table,names:Object.keys(states),own,contexts,distinct:own && Array.isArray(context),step};
}
// A coordinator sees its own data context, the type of each message and the
// data its sender chose to include.
// It never receives a child reference, a name or an incarnation, so every
// permutation of the population maps its runs onto runs of the same model.
function coordinator(parent) {
  if (parent===undefined) return;
  fields(parent,['context','on','replies']);
  dataKey(parent.context);
  if (!parent.on || Object.getPrototypeOf(parent.on)!==Object.prototype || !Object.keys(parent.on).length)
    throw Error('INVALID_PARENT_EVENTS');
  const {replies=[]}=parent;
  dataKey(replies);
  if (!Array.isArray(replies) || replies.length>64 || new Set(replies).size!==replies.length)
    throw Error('INVALID_REPLIES');
  replies.forEach(name);
  const rules={};
  for (const [type,rule] of Object.entries(parent.on)) {
    name(type);
    if (typeof rule==='function') { rules[type]={update:rule}; continue; }
    if (!rule || typeof rule!=='object') throw Error('INVALID_PARENT_HANDLER');
    fields(rule,['update','reply','broadcast']);
    if (!Object.keys(rule).length || Object.values(rule).some(fn=>typeof fn!=='function'))
      throw Error('INVALID_PARENT_HANDLER');
    if ((rule.reply || rule.broadcast) && !replies.length) throw Error('REPLIES_REQUIRED');
    rules[type]={...rule};
  }
  // All three callbacks read the context before the update. An answer is a
  // declared type or null, so the callback cannot choose a recipient.
  const answer=(fn,event,context)=>{
    const value=fn?twice(fn,context,event,'IMPURE_PARENT'):null;
    if (value!==null && !replies.includes(value)) throw Error('UNDECLARED_REPLY');
    return value;
  };
  const handle=(type,context,data)=>{
    const {update,reply,broadcast}=rules[type],event=data===undefined?{type}:{type,data};
    return {context:update?twice(update,context,event,'IMPURE_PARENT'):context,
      reply:answer(reply,event,context),broadcast:answer(broadcast,event,context)};
  };
  return {parent,handle,replies,rules};
}
function prepare(runtime,input) {
  fields(input,['count','child','events','invariant','forbidStates','staticReduction','symmetry','maxStates','maxDepth','maxFrontier','parent','parentEvents','replyDelivery','duplicateReplies','lostReplies','awaiting']);
  const hub=coordinator(input.parent);
  const parentEvents=input.parentEvents??[];
  if (!Array.isArray(parentEvents) || (parentEvents.length && !hub) || parentEvents.length>64 ||
      new Set(parentEvents).size!==parentEvents.length) throw Error('INVALID_PARENT_EVENTS');
  dataKey(parentEvents);
  // Delayed answers wait in the parent until the search delivers them.
  // ordered keeps the order per child, unordered allows overtaking.
  const {replyDelivery='immediate'}=input;
  if (!['immediate','ordered','unordered'].includes(replyDelivery)) throw Error('INVALID_REPLY_DELIVERY');
  const delayed=replyDelivery!=='immediate';
  if (delayed && !hub?.replies.length) throw Error('REPLIES_REQUIRED');
  // Budgets for the whole population, so they do not tell children apart.
  const {duplicateReplies=0,lostReplies=0}=input;
  for (const n of [duplicateReplies,lostReplies])
    if (!Number.isSafeInteger(n) || n<0 || n>16) throw Error('INVALID_REPLY_FAULTS');
  if ((duplicateReplies || lostReplies) && !delayed) throw Error('REPLY_DELIVERY_REQUIRED');
  if (delayed && hub.replies.length*input.count*(1+(duplicateReplies?3:0)+(lostReplies?1:0))>10000)
    throw Error('INVALID_REPLICA_OPTIONS');
  for (const type of parentEvents) {
    name(type);
    if (!Object.hasOwn(hub.parent.on,type)) throw Error('UNKNOWN_PARENT_EVENT');
    // An external input has no child sender to answer.
    if (hub.rules[type].reply) throw Error('REPLY_REQUIRES_SENDER');
  }
  const local=input.forbidStates!==undefined;
  const {count,child,events,staticReduction=false,symmetry=true,maxStates,maxDepth,maxFrontier}=input;
  if (!Number.isSafeInteger(count) || count<1 || count>1024 ||
      !Array.isArray(events) || !events.length || events.length*count>10000 ||
      typeof staticReduction!=='boolean' || typeof symmetry!=='boolean' ||
      (local ? input.invariant!==undefined : typeof input.invariant!=='function')) throw Error('INVALID_REPLICA_OPTIONS');
  dataKey(events);
  events.forEach(name);
  const kid=behaviour(child,count),{initial,table,names}=kid;
  for (const id of names) for (const [type,edges] of Object.entries(table[id])) for (const {send} of edges) {
    if (send===undefined) continue;
    // A message carries its type and chosen data, never the sender.
    if (!hub) throw Error('SEND_REQUIRES_PARENT');
    name(send);
    if (!Object.hasOwn(hub.parent.on,send)) throw Error('UNKNOWN_PARENT_EVENT');
    // An immediate answer ends the exchange. Otherwise one input could
    // start an endless conversation that the runtime drains in a single
    // step. A delayed answer is a step of its own, under the limits.
    if (!delayed && hub.replies.includes(type)) throw Error('SEND_ON_REPLY');
  }
  for (const type of hub?.replies??[])
    if (!names.some(id=>Object.hasOwn(table[id],type))) throw Error('UNHANDLED_REPLY');
  // This closed grammar has no actions, actor references or timers.
  // Without a parent every run projects onto independent copies of one
  // transition table, and a local violation has a witness using one copy.
  // A counts callback can observe combinations, and a parent couples the
  // copies through its context, so neither licenses this projection.
  const forbidden=local?input.forbidStates:[];
  dataKey(forbidden);
  if (!Array.isArray(forbidden) || (local && !forbidden.length) ||
      !Array.from(forbidden).every(id=>typeof id==='string' && Object.hasOwn(table,id)))
    throw Error('INVALID_FORBIDDEN_STATES');
  const {awaiting=[]}=input;
  dataKey(awaiting);
  if (!Array.isArray(awaiting) || (input.awaiting!==undefined && !awaiting.length) ||
      !awaiting.every(id=>typeof id==='string' && Object.hasOwn(table,id))) throw Error('INVALID_AWAITING_STATES');
  const invariant=local?counts=>forbidden.every(id=>counts[id]===0):input.invariant;
  // XState merges a returned context into the old one. User data therefore
  // sits in one field that is replaced as a whole, so keys can disappear.
  const machine=data=>runtime.createMachine({initial,...(kid.own?{context:{user:tidy(data)}}:{}),
    states:Object.fromEntries(names.map(id=>[id,{on:Object.fromEntries(Object.keys(table[id]).map(type=>[type,
      ({context,parent,self},enq)=>{
        const out=kid.step(id,context?.user,type);
        if (!out) return;
        // The sender reaches only the wrapper below, never a user callback.
        if (out.send!==undefined) enq.sendTo(parent,{type:out.send,
          ...(Object.hasOwn(out,'payload')?{data:out.payload}:{}),...(hub.rules[out.send].reply?{sender:self}:{})});
        return {target:out.target,...(kid.own?{context:{user:out.data}}:{})};
      }]))}]))});
  const shared=kid.distinct?undefined:machine(kid.contexts[0]);
  const invoke=Array.from({length:count},(_,i)=>({id:'unit'+i,src:shared??machine(kid.contexts[i])}));
  // Waiting answers are part of the parent state, one list per child. User
  // callbacks receive only the user part of this context.
  const position=new Map(invoke.map(({id},i)=>[id,i]));
  function post(net,i,type) {
    const queue=[...net[i],type];
    if (replyDelivery==='unordered') queue.sort();
    return net.map((q,j)=>j===i?queue:q);
  }
  const respond=type=>({context,event,children},enq)=>{
    const out=hub.handle(type,context.user,event.data);
    if (!delayed) {
      // Answers only change local states, and every child gets the same
      // broadcast, so delivery order among children is not observable.
      if (out.reply!==null) enq.sendTo(event.sender,{type:out.reply});
      if (out.broadcast!==null) for (const {id} of invoke) enq.sendTo(children[id],{type:out.broadcast});
      return {context:{user:out.context}};
    }
    let net=context.net;
    if (out.reply!==null) {
      const i=position.get(event.sender.id);
      if (i===undefined) throw Error('UNKNOWN_SENDER');
      net=post(net,i,out.reply);
    }
    if (out.broadcast!==null) for (let i=0;i<count;i++) net=post(net,i,out.broadcast);
    return {context:{...context,user:out.context,net}};
  };
  // The dot keeps these events apart from every user type. A copy is marked
  // with a character no name can hold: it reaches the child like the
  // original, but it is not counted as a waiting answer.
  const DELIVER='stateprove.deliver',LOSE='stateprove.lose';
  const entry=({message,copy})=>copy?message+'+':message;
  // Under ordered delivery only the oldest answer can arrive or be lost.
  const waiting=({net,copies,losses},event)=>{
    const queue=net[position.get(event.to)],text=entry(event);
    if (event.repeat && !copies || event.type===LOSE && !losses) return -1;
    return replyDelivery==='ordered'?(queue[0]===text?0:-1):queue.indexOf(text);
  };
  const deliver=({context,event,children},enq)=>{
    const i=position.get(event.to),k=waiting(context,event);
    if (k<0) throw Error('NOT_IN_FLIGHT');
    const queue=[...context.net[i]];
    // A repeated answer leaves its copy in the same place, so a copy never
    // arrives behind a later answer of an ordered channel.
    queue.splice(k,1,...(event.repeat?[event.message+'+']:[]));
    if (replyDelivery==='unordered') queue.sort();
    const net=context.net.map((q,j)=>j===i?queue:q);
    if (event.type===LOSE) return {context:{...context,net,losses:context.losses-1}};
    enq.sendTo(children[event.to],{type:event.message});
    return {context:{...context,net,copies:context.copies-(event.repeat?1:0)}};
  };
  const root=runtime.createMachine(!hub?{id:'population',initial:'active',states:{active:{invoke}}}:
    {id:'population',initial:'active',
      context:{user:tidy(hub.parent.context),
        ...(delayed?{net:Array.from({length:count},()=>[]),copies:duplicateReplies,losses:lostReplies}:{})},
      states:{active:{invoke,on:{...Object.fromEntries(Object.keys(hub.parent.on).map(type=>[type,respond(type)])),
        ...(delayed?{[DELIVER]:deliver,[LOSE]:deliver}:{})}}}});
  const model={root};
  const [s]=runtime.initialSystemTransition(model);
  const refs=invoke.map(({id})=>s.actors[s.root].snapshot.children[id]);
  const addresses=refs.map(r=>r['@actor']);
  // Children with different data are not copies of each other.
  const representatives=staticReduction && local && !hub && !kid.distinct && !awaiting.length?refs.slice(0,1):refs;
  const deliveries=representatives.flatMap(ref=>events.map(type=>({
    address:ref['@actor'],incarnation:ref.incarnation,event:{type}
  })));
  // Inputs to the parent follow the per-child inputs, each delivered once.
  const offset=deliveries.length;
  for (const type of parentEvents)
    deliveries.push({address:s.root,incarnation:s.actors[s.root].incarnation,event:{type}});
  function check(rows,context) {
    const counts=Object.fromEntries(names.map(k=>[k,0]));
    for (const {state} of rows) counts[state]++;
    const args=[Object.freeze(counts)];
    if (hub) args.push(view(context.user));
    // Waiting answers are counted by type, never listed by child.
    if (delayed) {
      const inFlight=Object.fromEntries(hub.replies.map(k=>[k,0]));
      for (const queue of context.net) for (const type of queue)
        if (Object.hasOwn(inFlight,type)) inFlight[type]++;
      args.push(Object.freeze(inFlight));
    }
    // Sorted by content, so a position in this list identifies no child.
    if (kid.own) args[3]=view(rows.map(row=>[JSON.stringify(dataKey(row)),row])
      .sort(([a],[b])=>a<b?-1:a>b?1:0).map(([,row])=>row));
    return invariant(...args);
  }
  const row=({value,context})=>kid.own?{state:value,context:context.user}:{state:value};
  const rowsOf=t=>addresses.map(a=>row(t.actors[a].snapshot));
  const context=t=>t.actors[t.root].snapshot.context;
  const actorInvariant=t=>check(invoke.map(({id})=>row(t.children[id].getSnapshot())),t.context);
  // Replay looks up a delivery step here. The search offers only answers
  // that are waiting, see quotient.
  const deliverOps=delayed?invoke.flatMap(({id})=>hub.replies.flatMap(message=>{
    const op={type:DELIVER,to:id,message};
    return [op,...(duplicateReplies?[{...op,repeat:true},{...op,copy:true},{...op,copy:true,repeat:true}]:[]),
      ...(lostReplies?[{type:LOSE,to:id,message}]:[])];
  })):[];
  const options={events:deliverOps,deliveries,maxStates,maxDepth,maxFrontier,invariant:t=>check(rowsOf(t),hub&&context(t))};

  // Each actor carries its remaining inputs through a permutation. Equal
  // state counts alone would merge histories with different future choices.
  // Equal events are interchangeable. The search offers the first remaining
  // one, so the remaining inputs of a child have one form.
  const kind=events.map(type=>events.indexOf(type));
  function signatures(t,pending) {
    const net=delayed?context(t).net:undefined;
    const rows=addresses.map((address,i)=>{
      const {value,context}=t.actors[address].snapshot,row=[value];
      if (kid.own) row.push(dataKey(context.user));
      if (net) row.push(net[i]);
      return row;
    });
    for (const i of pending) if (i<offset) rows[Math.floor(i/events.length)].push(kind[i%events.length]);
    return rows.map(row=>JSON.stringify(row));
  }
  const effective=({state,context:data},type)=>{
    const out=kid.step(state,data,type);
    // A self-loop that notifies the parent still changes the system.
    return out!==undefined && (out.target!==state || out.send!==undefined || (kid.own && !same(out.data,data)));
  };
  // Nothing can happen any more, yet a child is still awaiting. Answers in
  // flight, unsent parent inputs and inputs that a child handles in its
  // present state could all still help, so they rule this verdict out.
  const stuck=!awaiting.length?undefined:(t,pending)=>{
    if (delayed && context(t).net.some(queue=>queue.length)) return false;
    const now=rowsOf(t);
    return now.some(({state})=>awaiting.includes(state)) && !pending.some(i=>i>=offset ||
      effective(now[Math.floor(i/events.length)],events[i%events.length]));
  };
  function quotient(graph) {
    graph.stuck=stuck;
    if (delayed) {
      const all=graph.choices;
      graph.choices=(t,pending)=>{
        const c=context(t);
        return all(t,pending).filter(({delivery,event})=>delivery!==undefined || waiting(c,event)>=0);
      };
    }
    // A delivery that leaves this local state unchanged is optional. Any
    // continuation can omit it while retaining the unused input forever.
    // An awaited child must not use up its way out while that input has no
    // effect, so the check for stuck children always omits such inputs.
    if (staticReduction || stuck) {
      const all=graph.choices;
      graph.choices=(t,pending)=>all(t,pending).filter(op=>{
        // Consuming a waiting answer always changes the system.
        if (op.delivery===undefined || op.delivery>=offset) return true;
        return effective(row(t.actors[op.address].snapshot),op.event.type);
      });
    }
    if (!symmetry) return graph;
    const choices=graph.choices;
    // With a parent the key adds its whole context and the unsent parent
    // inputs. Neither depends on which child sent which message.
    graph.populationKey=!hub?(t,pending)=>JSON.stringify(signatures(t,pending).sort()):
      (t,pending)=>JSON.stringify([dataKey(delayed?[context(t).user,context(t).copies,context(t).losses]:context(t).user),signatures(t,pending).sort(),pending.filter(i=>i>=offset)]);
    graph.choices=(t,pending)=>{
      const rows=signatures(t,pending),seen=new Set();
      return choices(t,pending).filter(op=>{
        const i=op.delivery;
        if (i>=offset) return true;
        const key=i===undefined?rows[position.get(op.event.to)]+'>'+[op.event.type,entry(op.event),!!op.event.repeat]:
          rows[Math.floor(i/events.length)]+'#'+kind[i%events.length];
        if (seen.has(key)) return false;
        seen.add(key);
        return true;
      });
    };
    return graph;
  }
  return {model,options,actorInvariant,quotient,stuck};
}
module.exports={prepare};
