'use strict';
// Match public child references by their local invoke names. Never parse
// addresses or use the system registry to guess a replacement recipient.
function matchTree(root,state,bindings,key,blocked,clock) {
  const seen=new Set(),refs=new Set();
  const mismatch=()=>{throw Error('ACTOR_MISMATCH');};
  function visit(ref,address,incarnation) {
    if (!ref || seen.has(address) || refs.has(ref)) mismatch();
    seen.add(address);
    refs.add(ref);
    const record=state.actors[address];
    if (!record || record.incarnation!==incarnation) mismatch();
    const old=bindings.get(address);
    if (old && (old.incarnation===incarnation)!==(old.ref===ref)) mismatch();
    bindings.set(address,{incarnation,ref});
    const live=ref.getSnapshot(),expected=record.snapshot;
    const view=s=>[s.status,s.value,s.context,Object.keys(s.children??{}).sort()];
    if (live.status==='error' || key(view(live))!==key(view(expected))) mismatch();
    for (const [name,link] of Object.entries(expected.children??{}))
      visit(live.children[name],link['@actor'],link.incarnation);
  }
  visit(root,state.root,state.actors[state.root].incarnation);
  for (const [address,record] of Object.entries(state.actors))
    if (record.snapshot.status==='active' && !seen.has(address)) mismatch();
  for (const b of blocked||[]) {
    if (b.reason==='EXPIRED') {
      if (clock.now()!==b.now || b.now<=b.notAfterMs) mismatch();
      continue;
    }
    const live=bindings.get(b.address);
    if (!live) mismatch();
    if (b.reason==='REPLACED') {
      if (!seen.has(b.address) || live.incarnation===b.incarnation) mismatch();
    } else if (live.incarnation!==b.incarnation || live.ref.getSnapshot().status==='active') mismatch();
  }
}
module.exports={matchTree};
