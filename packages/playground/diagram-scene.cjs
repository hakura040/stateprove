'use strict';
// (design v5.39 §168; the split of the screen, step 4): the scene of the diagram (the boxes, lines, labels and marks of one level,
// what the screen draws), out of screen/app.html word for word: focusScene, with the helpers only it uses (labShort, MK_PICK) and the
// marks MK (the screen also takes MK from here). What the screen kept is given to it:
//   mode           the way of drawing the lines (the screen's routeMode(): 'ortho4' or 'bundle'), not read here
//   focusGeometry  (M, F) -> the geometry of the level (the screen's, the part diagramGeometry with that mode)
//   helpers        the small helpers of the screen it draws with (RC, TX, isAnc, labOf, leaves, short, subDepth, trunc): one copy, in the
//                  screen (TX makes React elements); before, the scene found them in the screen's scope
// The handlers of o (onState, onEdge, ...) are put in the scene as they come. No file is read and no node module is used; it is put in
// the screen as window.SML_PARTS.diagramScene (tools/screen/parts_bundle.cjs).
function labShort(ts,cov){const evs=[...new Set(ts.map(t=>t.ev))];let s=evs[0]||'';if(evs.length>1)s+=' +'+(evs.length-1);else if(ts.length>1)s+=' ×'+ts.length;if(cov){const k=ts.filter(t=>cov.trans.has(t.id)).length;s+=ts.length>1?' ('+k+'/'+ts.length+')':k?' ✓':''}return s}
const MK={added:{fill:'#dcf5e8',line:'#1f8a5c',mk:'green',label:'＋追加'},changed:{fill:'#fff1d6',line:'#c47f00',mk:'amber',label:'変更'},removed:{fill:'#fde8e8',line:'#c0392b',mk:'c1',label:'削除'}};
const MK_PICK=ks=>ks.includes('removed')?'removed':ks.includes('added')?'added':ks.includes('changed')?'changed':null;
function focusScene(M,F,o,mode,focusGeometry,helpers){const{RC,TX,isAnc,labOf,leaves,short,subDepth,trunc}=helpers;
 const en=o.lang==='en';
 const layouts=M._geometry||(M._geometry=new Map());const V4=mode==='ortho4',GK=F+'|'+mode,V3=mode==='ortho3'&&!o.cov&&!o.why&&!o.mark,PAL=['#2f6fb3','#b8532e','#23836b','#a8396b','#6a7a1c','#2f7f99','#8a5a2b'];if(!layouts.has(GK))layouts.set(GK,focusGeometry(M,F));
 const {S,fs,kids,pre,repOf,N,E,hidden,comp,init,n,R,W,H,fx,fy,fw,fh,entryKeys,exitKeys,obs}=layouts.get(GK);
 const sel=o.sel||{},selS=sel.kind==='state'?sel.id:null,selK=sel.kind==='edge'?sel.key:null,selT=sel.kind==='trans'?sel.id:null,selP=sel.kind==='portal'?sel.key:null;
 const anySel=!!(selS||selK||selT||selP);
 const rects1=[],paths=[],circles=[],rects2=[],texts=[];
 const boxes=new Map();const cells=(b,visit)=>{for(let x=Math.floor(b[0]/128);x<=Math.floor((b[0]+b[2])/128);x++)for(let y=Math.floor(b[1]/128);y<=Math.floor((b[1]+b[3])/128);y++)if(visit(x+','+y))return true;return false};
 const addPlaced=b=>cells(b,k=>{if(!boxes.has(k))boxes.set(k,[]);boxes.get(k).push(b);return false});
 const overlaps=b=>cells(b,k=>(boxes.get(k)||[]).some(p=>p[0]<b[0]+b[2]&&b[0]<p[0]+p[2]&&p[1]<b[1]+b[3]&&b[1]<p[1]+p[3]));
 kids.forEach(k=>{const r=R[k];addPlaced([r.x,r.y,r.w,r.h])});
 const place=(cx,cy,w,h)=>{const ok=b=>!overlaps(b);for(let i=0;i<7;i++){const dy=i===0?0:(i%2?-1:1)*Math.ceil(i/2)*(h+3);const b=[cx-w/2,cy-h/2+dy,w,h];if(ok(b)){addPlaced(b);return b}}const b=[cx-w/2,cy-h/2,w,h];addPlaced(b);return b};
 rects1.push(RC({x:fx,y:fy,w:fw,h:fh,rx:14,fill:'#ffffff',stroke:'#9fb0c2',sw:1.4,op:.96}));
 const SEG=[];Object.values(E).forEach(e=>{const p=e.pts;if(p)for(let i=0;i<p.length-1;i++)SEG.push({k:e.key,x0:Math.min(p[i][0],p[i+1][0]),x1:Math.max(p[i][0],p[i+1][0]),y0:Math.min(p[i][1],p[i+1][1]),y1:Math.max(p[i][1],p[i+1][1])})});
 const LB=V4?Object.values(E).filter(e=>e.pts&&!e.joinE).map(e=>{const p=e.pts[e.pts.length-1];return[p[0]-12,p[1]-12,24,24]}):[],bo=(b,o,m)=>b[0]<o.x+o.w+m&&o.x<b[0]+b[2]+m&&b[1]<o.y+o.h+m&&o.y<b[1]+b[3]+m;
 const placeLabel=(e,full,compact)=>{const P=e.pts;let tot=0;for(let i=0;i<P.length-1;i++)tot+=Math.abs(P[i+1][0]-P[i][0])+Math.abs(P[i+1][1]-P[i][1]);
  const scan=(txt,rx)=>{const w=Math.min(260,txt.length*6.7+18),h=20;let best=null,acc=0;
   for(let i=0;i<P.length-1;i++){const a=P[i],b=P[i+1],L=Math.abs(b[0]-a[0])+Math.abs(b[1]-a[1]),hz=a[1]===b[1],steps=Math.max(1,Math.floor(L/8));
    for(let j=0;j<=steps;j++)for(const off of rx?[0,1,-1,2,-2,3,-3]:[0,1,-1]){const t=j/steps,al=acc+L*t;if(rx?(al<4||tot-al<10):(al<16||tot-al<24))continue;const x=a[0]+(b[0]-a[0])*t+(hz?0:off*(w/2+6)),y=a[1]+(b[1]-a[1])*t+(hz?off*14:0);
     const box=[x-w/2,y-h/2,w,h];if(obs.some(o=>bo(box,o,o.kind==='head'?0:3)))continue;if(LB.some(q=>box[0]<q[0]+q[2]+3&&q[0]<box[0]+box[2]+3&&box[1]<q[1]+q[3]+2&&q[1]<box[1]+box[3]+2))continue;
     let c=SEG.reduce((n,s)=>n+(s.k!==e.key&&s.x0<box[0]+box[2]&&s.x1>box[0]&&s.y0<box[1]+box[3]&&s.y1>box[1]?1:0),0)*60+Math.abs(al-tot/2)*.08+(hz?0:V3?34:6);
     if(hz&&L<w+10&&!off)c+=(w+10-L)*.5;if(off)c+=(hz?18:10)*Math.abs(off);c+=Math.max(0,w-130)*.25;if(!best||c<best.c)best={c,box,txt:trunc(txt,Math.floor((w-14)/6.7))}}
    acc+=L}
   return best};
  let b=scan(full);if(compact!==full&&(!b||b.c>=60)){const b2=scan(compact);if(b2&&(!b||b2.c<b.c-20))b=b2}
  if(!b)b=scan(compact,1);
  if(!b){const txt=compact,w=Math.min(260,txt.length*6.7+18),h=20;let box=[e.mid[0]-w/2,e.mid[1]-h/2,w,h];const hit=q=>LB.some(z=>q[0]<z[0]+z[2]+3&&z[0]<q[0]+q[2]+3&&q[1]<z[1]+z[3]+2&&z[1]<q[1]+q[3]+2)||obs.some(o=>bo(q,o,o.kind==='head'?0:2));
   for(let i=1;i<40&&hit(box);i++){const dy=(i%2?1:-1)*Math.ceil(i/2)*11;const q=[box[0],e.mid[1]-h/2+dy,w,h];if(!hit(q)){box=q;break}}b={box,txt:trunc(txt,Math.floor((w-14)/6.7))}}
  LB.push(b.box);return b};
 paths.push({d:`M${fx},${fy+48} H${fx+fw}`,stroke:'#e1e6ec',sw:1,dash:'',marker:'',op:1});
 texts.push(TX(fx+18,fy+31,F?short(F):M.name,16,700,'#1d2a36'));
 texts.push(TX(fx+fw-16,fy+30,F?(en?'Level '+F.split('.').length+' of '+M.maxDepth:F.split('.').length+'階層目 / 最大'+M.maxDepth+'階層'):(en?'Top level':'最上位'),11.5,400,'#7a8794','end'));
 const sharedSel=e=>e.key===selK||e.ts.some(t=>t.id===selT)||(selP&&(e.from===selP||e.to===selP));
 Object.values(E).forEach(e=>{const portal=!N[e.from]||!N[e.to],wild=e.from.startsWith('W:');const fired=e.ts.some(t=>o.last.has(t.id));const isSel=sharedSel(e);const touch=selS&&(e.from===selS||e.to===selS);const faded=anySel&&!isSel&&!touch;
  let stroke=wild?'#8b6fc6':portal?'#9aa8b6':'#5b6b7c',mk=wild?'purple':portal?'light':'gray',sw=portal?1.3:1.7,dash=portal?'5 4':'';
  if(o.cov){const c=e.ts.filter(t=>o.cov.trans.has(t.id)).length;if(c===e.ts.length){stroke='#2d8b57';mk='green'}else if(!c){stroke='#c4ceda';mk='light'}}
  if(o.why){const ws=e.ts.map(t=>o.why[t.id]).filter(Boolean);if(ws.includes('fire')){stroke='#2d8b57';mk='green';sw=2.6;dash=''}else if(ws.length){stroke='#d08f00';mk='amber';dash='3 3'}else{stroke='#c4ceda';mk='light'}}
  if(V3&&!portal&&e.ci!=null){stroke=PAL[e.ci];mk='c'+e.ci;sw=1.8}
  const dk=o.mark?MK_PICK(e.ts.map(t=>o.mark.transitions[t.id])):null;if(dk){stroke=MK[dk].line;mk=MK[dk].mk;sw=2.6;dash=dk==='removed'?'6 4':''}
  const hov=V3&&o.hover===e.key&&!anySel;
  if(isSel||touch){if(!(V3&&!portal&&e.ci!=null)){stroke='#0b5e9e';mk='blue'}sw=V3?3:2.4}
  if(hov)sw=3;
  if(fired){stroke='#d08f00';mk='amber';sw=2.8}
  const hl=isSel||touch||fired;const dim=V3&&o.hover&&!anySel&&!hov;
  paths.push({d:hl&&e.fullD?e.fullD:e.d,stroke,sw,dash,marker:e.joinE&&!(hl&&e.fullD)?'':'url(#'+((V4||mode==='bundle')&&e.pts?'u-':'f-')+mk+')',op:faded?.22:dim?.3:1});
  (e.dots||[]).forEach(p=>circles.push({x:p[0],y:p[1],r:3.4,fill:stroke}));
  const pick=portal?()=>o.onPortal(N[e.from]?e.to:e.from):()=>o.onEdge(e.key);
  if(e.pts)for(let i=0;i<e.pts.length-1;i++){const a=e.pts[i],q=e.pts[i+1];rects2.push(RC({x:Math.min(a[0],q[0])-5,y:Math.min(a[1],q[1])-5,w:Math.abs(q[0]-a[0])+10,h:Math.abs(q[1]-a[1])+10,rx:0,fill:'transparent',stroke:'none',sw:0,onClick:pick,cursor:'pointer',onEnter:V3&&o.onHover?()=>o.onHover(e.key):null,onLeave:V3&&o.onHover?()=>o.onHover(null):null}))}
  if(e.stub){const b=e.stub;rects2.push(RC({x:b.x,y:b.y,w:b.w,h:b.h,rx:11,fill:fired?'#fff4dc':'#f6f2fd',stroke:isSel?'#0b5e9e':fired?'#d08f00':'#8b6fc6',sw:isSel||fired?1.6:1.1,dash:isSel?'':'4 3',op:faded?.35:1,onClick:()=>o.onPortal(e.from),cursor:'pointer'}));texts.push(TX(b.x+b.w/2,b.y+15,b.txt,11.5,700,'#5b3f99','middle',faded?.4:1))}
  if(!portal&&e.pts&&obs){const lp=placeLabel(e,labOf(e.ts,o.cov),labShort(e.ts,o.cov));const b=lp.box;const t2=lp.txt;const lc=V3&&e.ci!=null?PAL[e.ci]:null;
   rects2.push(RC({x:b[0],y:b[1],w:b[2],h:b[3],rx:10,fill:dk?MK[dk].fill:'#ffffff',stroke:fired?'#d08f00':dk?MK[dk].line:lc?lc:isSel?'#0b5e9e':'#d5dce4',sw:fired||isSel||hov||dk?1.8:lc?1.1:1,op:faded?.3:dim?.35:1,onClick:()=>o.onEdge(e.key),cursor:'pointer',onEnter:V3&&o.onHover?()=>o.onHover(e.key):null,onLeave:V3&&o.onHover?()=>o.onHover(null):null}));
   texts.push(TX(b[0]+b[2]/2,b[1]+14,t2,12,600,fired?'#8a5d00':dk?MK[dk].line:lc||'#2b3a48','middle',faded?.35:dim?.4:1))}
  else if(!portal){const txt=labOf(e.ts,o.cov);const w=Math.min(260,txt.length*6.7+18);const b=place(e.mid[0],e.mid[1],w,20);const t2=trunc(txt,Math.floor((w-14)/6.7));
   rects2.push(RC({x:b[0],y:b[1],w:b[2],h:b[3],rx:10,fill:dk?MK[dk].fill:'#ffffff',stroke:fired?'#d08f00':dk?MK[dk].line:isSel?'#0b5e9e':'#d5dce4',sw:fired||isSel||dk?1.6:1,op:faded?.3:1,onClick:()=>o.onEdge(e.key),cursor:'pointer'}));
   texts.push(TX(b[0]+b[2]/2,b[1]+14,t2,12,600,fired?'#8a5d00':dk?MK[dk].line:'#2b3a48','middle',faded?.35:1))}});
 if(init){const r=R[init];circles.push({x:r.x-40,y:r.y+r.h/2,r:6,fill:'#1d2a36'});paths.push({d:`M${r.x-34},${r.y+r.h/2} H${r.x-2}`,stroke:'#1d2a36',sw:1.5,dash:'',marker:'url(#f-gray)',op:1})}
 const actRep=o.act?repOf(o.act):null;
 kids.forEach(k=>{const r=R[k],c=comp(k),act=k===actRep,isSel=selS===k;const m=o.match&&o.match.some(x=>isAnc(k,x));const faded=anySel&&!isSel&&!(selS==null&&false);
  const lv=c?leaves(M,k):[k];const covN=o.cov?lv.filter(x=>o.cov.states.has(x)).length:0;const visited=o.cov&&(o.cov.states.has(k));
  if(c){const sd=Math.min(2,subDepth(M,k));for(let i=sd;i>=1;i--)rects2.push(RC({x:r.x+i*5,y:r.y+i*5,w:r.w,h:r.h,rx:10,fill:'#eef2f6',stroke:'#c4ceda',sw:1}))}
  let fill=act?'#e6f1fb':m?'#fff6cc':c?'#f6f9fc':'#ffffff',stroke=isSel?'#d9a400':act?'#1677bc':c?'#7b8da0':'#8494a5',sw=isSel||act?2.4:1.3,dash='';
  if(o.cov&&!act){fill=visited?(c?'#eef8f2':'#e3f4ea'):'#ffffff';if(!visited){dash='4 3';stroke=isSel?'#d9a400':'#a5b1bd'}}
  const nk=o.mark?o.mark.states[k]||null:null;const nIn=o.mark&&!nk&&c&&(Object.keys(o.mark.states).some(x=>x!==k&&isAnc(k,x))||M.T.some(t=>o.mark.transitions[t.id]&&[t.src,t.tgt].some(x=>x&&x!==k&&isAnc(k,x))));
  if(nk){if(!act)fill=MK[nk].fill;if(!isSel&&!act)stroke=MK[nk].line;sw=Math.max(sw,2.6);if(nk==='removed')dash='6 4'}else if(nIn){if(!isSel&&!act)stroke='#c47f00';sw=Math.max(sw,2);dash='7 4'}
  rects2.push(RC({x:r.x,y:r.y,w:r.w,h:r.h,rx:c?10:8,fill,stroke,sw,dash,onClick:()=>o.onState(k),onDbl:c?()=>o.onOpen(k):null,cursor:'pointer'}));
  if(nk||nIn){const bt=en?({added:'Added',changed:'Changed',removed:'Removed'}[nk]||'Changes inside'):nk?MK[nk].label:'中に差分',bw=bt.length*11+14;rects2.push(RC({x:r.x+r.w-bw-8,y:r.y-10,w:bw,h:20,rx:10,fill:nk?MK[nk].line:'#c47f00',stroke:'#ffffff',sw:1.5}));texts.push(TX(r.x+r.w-8-bw/2,r.y+4,bt,11,700,'#ffffff','middle'))}
  if(c){const s=S[k];texts.push(TX(r.x+14,r.y+25,trunc(s.short,24),14.5,700,act?'#0b5e9e':'#1d2a36'));
   texts.push(TX(r.x+14,r.y+45,s.kids.length+(en?' states · ':'状態 · 内部 ')+N[k].inner.length+(en?' transitions':'遷移')+(o.cov?(en?' · visited ':' · 通過 ')+covN+'/'+lv.length:''),11.5,400,'#526170'));
   if(act&&o.act!==k)texts.push(TX(r.x+14,r.y+67,trunc('● '+o.act.slice(k.length+1),Math.floor((r.w-24)/6.6)),12,700,'#0b5e9e'));
   else texts.push(TX(r.x+14,r.y+67,trunc(s.kids.map(short).join(' · '),Math.floor((r.w-24)/6.1)),11,400,'#7a8794'));
   texts.push(TX(r.x+r.w-12,r.y+r.h-11,(en?'Open ›':'開く ›'),11.5,700,'#075d9f','end'));
   rects2.push(RC({x:r.x+r.w-58,y:r.y+r.h-26,w:52,h:22,fill:'transparent',stroke:'none',sw:0,onClick:()=>o.onOpen(k),cursor:'pointer'}))}
  else texts.push(TX(r.x+r.w/2,r.y+r.h/2+5,trunc(S[k].short,22),13.5,600,act?'#0b5e9e':'#1d2a36','middle'));
  if(N[k].loops.length){const x=r.x+r.w,y=r.y;paths.push({d:`M${x-40},${y} C${x-40},${y-36} ${x+4},${y-36} ${x-10},${y}`,stroke:N[k].loops.some(t=>o.last.has(t.id))?'#d08f00':(o.mark&&MK_PICK(N[k].loops.map(t=>o.mark.transitions[t.id])))?MK[MK_PICK(N[k].loops.map(t=>o.mark.transitions[t.id]))].line:'#5b6b7c',sw:o.mark&&MK_PICK(N[k].loops.map(t=>o.mark.transitions[t.id]))?2.6:1.6,dash:'',marker:'url(#f-'+(o.mark&&MK_PICK(N[k].loops.map(t=>o.mark.transitions[t.id]))?MK[MK_PICK(N[k].loops.map(t=>o.mark.transitions[t.id]))].mk:'gray')+')',op:1});texts.push(TX(x-6,y-30,trunc(labOf(N[k].loops,o.cov),30),11.5,600,'#2b3a48','start',1,'#fbfcfd'))}
 });
 [...entryKeys,...exitKeys].forEach(key=>{const r=R[key],wild=key.startsWith('W:'),isEntry=entryKeys.includes(key),raw=key.slice(2);const es=Object.values(E).filter(e=>e.from===key||e.to===key);const ts=es.flatMap(e=>e.ts);const fired=ts.some(t=>o.last.has(t.id));const isSel=selP===key||es.some(sharedSel);const faded=anySel&&!isSel&&!(selS&&es.some(e=>e.from===selS||e.to===selS));
  const anc=!wild&&isAnc(raw,F);
  const title=wild?(raw==='*'?(en?'from * (all states)':'from * 全状態'):'from '+short(raw.replace(/\.\*$/,''))+(raw.endsWith('.*')?'.*':(en?' (parent)':'（親）'))):(isEntry?'⇠ ':'')+(anc?'↑ ':'')+short(raw)+(isEntry?'':' ⇢');
  const evs=[...new Set(ts.map(t=>t.ev))];const sub=trunc(evs.slice(0,3).join(' / ')+(evs.length>3?' …':''),22)+' · '+ts.length+(en?' transitions':'件');
  rects2.push(RC({x:r.x,y:r.y,w:r.w,h:r.h,rx:21,fill:wild?'#f6f2fd':fired?'#fff4dc':'#f3f6f9',stroke:isSel?'#0b5e9e':fired?'#d08f00':wild?'#8b6fc6':'#9aa8b6',sw:isSel||fired?1.8:1.2,dash:isSel?'':'5 3',op:faded?.35:1,onClick:()=>o.onPortal(key),onDbl:wild?null:()=>o.goPath(raw),cursor:'pointer'}));
  texts.push(TX(r.x+r.w/2,r.y+17,trunc(title,24),12.5,700,wild?'#5b3f99':'#334353','middle',faded?.4:1));
  texts.push(TX(r.x+r.w/2,r.y+33,sub,11,400,'#7a8794','middle',faded?.4:1))});
 if(!kids.length)texts.push(TX(fx+fw/2,fy+100,(en?'No child states':'子状態はありません'),13,400,'#7a8794','middle'));
 const inner=kids.reduce((a,k)=>a+N[k].inner.length,0);
 return{W,H,vb:`0 0 ${W} ${H}`,rects1,paths,circles,rects2,texts,E,N,R,entryKeys,exitKeys,stats:{n,edges:Object.values(E).filter(e=>N[e.from]&&N[e.to]).reduce((a,e)=>a+e.ts.length,0),inner,portal:Object.values(E).filter(e=>!N[e.from]||!N[e.to]).reduce((a,e)=>a+e.ts.length,0),hidden:hidden.length}};
}

module.exports = { focusScene, labShort, MK, MK_PICK };
