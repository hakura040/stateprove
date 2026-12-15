'use strict';

const NP=(...xs)=>Object.assign(Object.create(null),...xs);
const short=p=>p?p.slice(p.lastIndexOf('.')+1):'';
const trunc=(s,n)=>s.length>n?s.slice(0,Math.max(1,n-1))+'…':s;
const isAnc=(a,b)=>a===''||b===a||b.startsWith(a+'.');
function focusGeometry(M,F,mode){
 const S=M.S,fs=S[F],kids=fs.kids.slice(),pre=F?F+'.':'';
 const inF=p=>!!p&&p!=='*'&&(F===''||p.startsWith(pre));
 const repOf=p=>inF(p)?pre+p.slice(pre.length).split('.')[0]:null;
 const lca=(a,b)=>{const A=a?a.split('.'):[],B=b.split('.'),r=[];for(let i=0;i<A.length&&i<B.length&&A[i]===B[i];i++)r.push(A[i]);return r.join('.')};
 const pkey=p=>{if(isAnc(p,F))return p;const l=lca(F,p);return(l?l+'.':'')+(l?p.slice(l.length+1):p).split('.')[0]};
 const N=NP();kids.forEach(k=>N[k]={inner:[],loops:[]});
 const E=NP(),hidden=[];
 const add=(from,to,t)=>{const k=from+'>'+to;(E[k]=E[k]||{key:k,from,to,ts:[]}).ts.push(t)};
 M.T.forEach(t=>{
  let s;
  if(t.src==='*')s={w:'*'};else{const wc=t.src.endsWith('.*');const b=wc?t.src.slice(0,-2):t.src;const r=repOf(b);s=r?{r}:isAnc(b,F)?{w:t.src}:{o:pkey(b)}}
  if(t.internal){if(s.r)N[s.r].loops.push(t);else hidden.push(t);return}
  let g;const r2=repOf(t.tgt);
  if(r2)g={r:r2};else if(t.tgt===F&&fs.initial)g={r:pre+fs.initial};else if(t.tgt===F)g=null;else g={o:pkey(t.tgt)};
  if(!g||(g.r&&!N[g.r])){hidden.push(t);return}
  if(s.r&&g.r){if(s.r===g.r){if(t.src===t.tgt&&t.src===s.r)N[s.r].loops.push(t);else N[s.r].inner.push(t)}else add(s.r,g.r,t)}
  else if(s.r&&g.o)add(s.r,'X:'+g.o,t);
  else if(s.o&&g.r)add('P:'+s.o,g.r,t);
  else if(s.w&&g.r)add('W:'+s.w,g.r,t);
  else hidden.push(t);
 });
 const comp=k=>S[k].kids.length>0;
 const dim=k=>comp(k)?{w:214,h:98}:{w:168,h:50};
 const adj=NP();kids.forEach(k=>adj[k]=[]);
 Object.values(E).forEach(e=>{if(N[e.from]&&N[e.to]&&!adj[e.from].includes(e.to))adj[e.from].push(e.to)});
 const init=fs.initial&&N[pre+fs.initial]?pre+fs.initial:null;
 const L=NP();const bfs=s0=>{if(L[s0]!=null)return;L[s0]=0;const q=[s0];while(q.length){const a=q.shift();adj[a].forEach(b=>{if(L[b]==null){L[b]=L[a]+1;q.push(b)}})}};
 if(init)bfs(init);kids.forEach(bfs);
 const n=kids.length,nL=n?Math.max(...kids.map(k=>L[k]))+1:0;
 const maxCols=n<=3?Math.max(1,n):Math.max(2,Math.min(nL,Math.ceil(Math.sqrt(n*1.7))));
 const maxRows=Math.max(2,Math.ceil(n/maxCols)+(n>6?0:1));
 const cmap=NP();kids.forEach(k=>{const c=nL<=maxCols?L[k]:Math.floor(L[k]*maxCols/nL);(cmap[c]=cmap[c]||[]).push(k)});
 const pos=NP(),cols=[];const predecessors=NP(),kidIndex=new Map(kids.map((k,i)=>[k,i]));kids.forEach(k=>predecessors[k]=[]);kids.forEach(k=>adj[k].forEach(to=>predecessors[to].push(k)));
 Object.keys(cmap).map(Number).sort((a,b)=>a-b).forEach(ci=>{const col=cmap[ci];const bc=k=>{const ps=predecessors[k].filter(p=>pos[p]);return ps.length?ps.reduce((a,p)=>a+pos[p].row,0)/ps.length:100+kidIndex.get(k)};col.sort((a,b)=>(L[a]-L[b])||(bc(a)-bc(b)));for(let i=0;i<col.length;i+=maxRows){const part=col.slice(i,i+maxRows);part.forEach((k,j)=>pos[k]={row:j,col:cols.length});cols.push(part)}});
 const entryKeys=[...new Set(Object.values(E).filter(e=>!N[e.from]).map(e=>e.from))];
 const exitKeys=[...new Set(Object.values(E).filter(e=>!N[e.to]).map(e=>e.to))];
 const RM=mode||'ortho4',ORTHO=RM!=='curve';const PW=178,PH=42,GX=ORTHO?148:132,GY=ORTHO?58:42,TP=ORTHO?30:0,BP=ORTHO?30:0;
 const fx=entryKeys.length?PW+76:24,fy=24;
 const colW=cols.map(c=>Math.max(...c.map(k=>dim(k).w)));
 const colH=cols.map(c=>c.reduce((a,k)=>a+dim(k).h,0)+(c.length-1)*GY);
 const innerH=Math.max(60,...colH,0);
 const loopPad=kids.some(k=>N[k].loops.length)?34:0;
 const R=NP();let cx=fx+74;
 cols.forEach((c,ci)=>{let y=fy+72+TP+(innerH-colH[ci])/2;c.forEach(k=>{const d=dim(k);R[k]={x:cx+(colW[ci]-d.w)/2,y,w:d.w,h:d.h};y+=d.h+GY});cx+=colW[ci]+GX});
 const fw=Math.max(380,cx-GX-fx+56+loopPad);let fh=72+TP+innerH+70+BP;
 const avgY=key=>{const ys=Object.values(E).filter(e=>e.from===key||e.to===key).map(e=>{const k=N[e.from]?e.from:e.to;return R[k].y+R[k].h/2});return ys.reduce((a,b)=>a+b,0)/Math.max(1,ys.length)};
 const stack=(keys,x)=>{const s=keys.slice().sort((a,b)=>avgY(a)-avgY(b));const tot=s.reduce((a,k)=>a+(ORTHO?Math.max(PH,16+Object.values(E).filter(e=>e.from===k||e.to===k).length*11):PH),0)+(s.length-1)*12;let y=Math.max(fy,fy+fh/2-tot/2);s.forEach(k=>{const ne=ORTHO?Object.values(E).filter(e=>e.from===k||e.to===k).length:0,ph=Math.max(PH,16+ne*11);R[k]={x,y,w:PW,h:ph,portal:true};y+=ph+12})};
 stack(entryKeys,22);stack(exitKeys,fx+fw+48);
 const W=exitKeys.length?fx+fw+48+PW+24:fx+fw+28;
 let H=Math.max(fy+fh,...Object.values(R).map(r=>r.y+r.h))+28;
 const ends=[];
 Object.values(E).forEach(e=>{const A=R[e.from],B=R[e.to];let sa,sb,kind;
  if(B.x>=A.x+A.w+16){sa='r';sb='l';kind='h'}else if(B.x+B.w<=A.x-16){sa='b';sb='b';kind='back'}
  else{const between=kids.some(k=>k!==e.from&&k!==e.to&&R[k].x<A.x+A.w&&R[k].x+R[k].w>A.x&&R[k].y>Math.min(A.y,B.y)&&R[k].y<Math.max(A.y,B.y));if(between){sa='r';sb='r';kind='side'}else if(B.y>A.y){sa='b';sb='t';kind='v'}else{sa='t';sb='b';kind='v'}}
  e.kind=kind;ends.push({e,w:'s',k:e.from,side:sa,o:B},{e,w:'t',k:e.to,side:sb,o:A})});
 const grp=NP();ends.forEach(en=>{const g=en.k+'|'+en.side;(grp[g]=grp[g]||[]).push(en)});
 Object.values(grp).forEach(list=>{const r=R[list[0].k],side=list[0].side,hz=side==='t'||side==='b';list.sort((a,b)=>hz?(a.o.x-b.o.x):(a.o.y-b.o.y));list.forEach((en,i)=>{const f=.18+.64*(i+1)/(list.length+1);const p=side==='r'?[r.x+r.w,r.y+r.h*f]:side==='l'?[r.x,r.y+r.h*f]:side==='t'?[r.x+r.w*f,r.y]:[r.x+r.w*f,r.y+r.h];en.e[en.w==='s'?'p0':'p3']=p})});
 let bl=0,sl=0;
 Object.values(E).forEach(e=>{const[x0,y0]=e.p0,[x3,y3]=e.p3;let c1,c2;
  if(e.kind==='h'){const dx=Math.max(40,(x3-x0)*.45);c1=[x0+dx,y0];c2=[x3-dx,y3]}
  else if(e.kind==='back'){const yb=Math.max(y0,y3)+44+(bl++%4)*12;c1=[x0,yb];c2=[x3,yb]}
  else if(e.kind==='side'){const xr=Math.max(x0,x3)+52+(sl++%4)*12;c1=[xr,y0];c2=[xr,y3]}
  else{const dy=(y3-y0)*.45;c1=[x0,y0+dy];c2=[x3,y3-dy]}
  e.d=`M${x0},${y0} C${c1[0]},${c1[1]} ${c2[0]},${c2[1]} ${x3},${y3}`;
  const t=.5,u=.5;e.mid=[u*u*u*x0+3*u*u*t*c1[0]+3*u*t*t*c2[0]+t*t*t*x3,u*u*u*y0+3*u*u*t*c1[1]+3*u*t*t*c2[1]+t*t*t*y3]});
 let obs=null;if(ORTHO){try{obs=orthoRoute({R,kids,N,E,entryKeys,exitKeys,init,fx,fy,fw,fh,W,H,bundle:RM==='bundle',v3:RM==='ortho3',v4:RM==='ortho4'})}catch(err){console.warn('orthoRoute fallback',err);obs=null}
  if(obs){let my=0;Object.values(E).forEach(e=>(e.pts||[]).forEach(p=>my=Math.max(my,p[1])));obs.forEach(o=>{if(o.kind!=='head'&&o.kind!=='out'&&!(R[o.key]&&R[o.key].portal))my=Math.max(my,o.y+o.h)});const nfh=Math.max(140,Math.ceil(my-fy+34));if(nfh<fh&&Object.values(E).every(e=>e.pts||!e.d)){fh=nfh;H=Math.max(fy+fh,...Object.values(R).map(r=>r.y+r.h))+28;obs[0].fh=fh;obs[2].y=fy+fh}}}
 return {S,fs,kids,pre,repOf,N,E,hidden,comp,init,n,R,W,H,fx,fy,fw,fh,entryKeys,exitKeys,obs};
}
function orthoRoute(G){
 const {R,kids,N,E,entryKeys,exitKeys,init,fx,fy,fw,fh,W,bundle,v3,v4}=G;const SP=v3?16:v4?13:12,OF=v4?22:14;
 const ov=(a,b,m)=>a.x<b.x+b.w+m&&b.x<a.x+a.w+m&&a.y<b.y+b.h+m&&b.y<a.y+a.h+m;
 const obs=[{x:fx,y:fy,w:fw,h:50,kind:'head'},{x:fx,y:-4000,w:fw,h:fy+4000,kind:'out'},{x:fx,y:fy+fh,w:fw,h:4000,kind:'out'}];
 Object.keys(R).forEach(k=>obs.push({x:R[k].x,y:R[k].y,w:R[k].w,h:R[k].h,kind:'node',key:k}));
 kids.forEach(k=>{if(N[k].loops.length){const r=R[k];obs.push({x:r.x+r.w-46,y:r.y-36,w:58,h:36,kind:'loop'})}});
 if(init){const r=R[init];obs.push({x:r.x-48,y:r.y+r.h/2-7,w:40,h:14,kind:'init'})}
 const edges=Object.values(E);
 edges.forEach(e=>{e.sk=e.from;e.stub=null;e.pts=null;
  if(e.from.startsWith('W:')&&N[e.to]){const raw=e.from.slice(2),evs=[...new Set(e.ts.map(t=>t.ev))];
   const txt=(raw==='*'?'∗ ':'∗ '+short(raw.replace(/\.\*$/,''))+' · ')+trunc(evs.join(' / '),28);
   const w=Math.round(txt.length*6.6+22),h=22,r=R[e.to];
   const cs=[[r.x+10,r.y-h-24],[r.x+r.w-w-10,r.y-h-24],[r.x+10,r.y+r.h+24],[r.x+r.w-w-10,r.y+r.h+24],[r.x+r.w+30,r.y-h-8],[r.x-w-30,r.y-h-8],[r.x+r.w+30,r.y+r.h+8],[r.x-w-30,r.y+r.h+8]];
   let b=null;for(const m of [22,14,8]){for(const [x,y] of cs){const c={x,y,w,h};if(!obs.some(o=>ov(c,o,m))){b=c;break}}if(b)break}
   if(!b)b={x:cs[0][0],y:cs[0][1],w,h};
   const key='S:'+e.key;R[key]=Object.assign({stub:true},b);e.sk=key;e.stub=Object.assign({txt},b);obs.push(Object.assign({kind:'node',key},b))}});
 const entrySet=new Set(entryKeys),exitSet=new Set(exitKeys),ports=NP();
 const mk=k=>{if(ports[k])return ports[k];const r=R[k],out=[];const sides=entrySet.has(k)?'r':exitSet.has(k)?'l':'rlbt';
  for(const s of sides){if(s==='l'||s==='r'){const n=Math.max(1,Math.floor((r.h-14)/(v3?14:v4?17:12))+1);for(let i=0;i<n;i++)out.push({k,s,x:s==='l'?r.x:r.x+r.w,y:n===1?r.y+r.h/2:r.y+7+(r.h-14)*i/(n-1)})}
   else{const n=Math.max(1,Math.floor((r.w-28)/(v4?26:20))+1);for(let i=0;i<n;i++)out.push({k,s,x:n===1?r.x+r.w/2:r.x+14+(r.w-28)*i/(n-1),y:s==='t'?r.y:r.y+r.h})}}
  return ports[k]=out};
 edges.forEach(e=>{if(R[e.sk]&&R[e.to]){mk(e.sk);mk(e.to)}});
 if(init){const r=R[init],cy=r.y+r.h/2;const ls=mk(init).filter(p=>p.s==='l').sort((a,b)=>Math.abs(a.y-cy)-Math.abs(b.y-cy));if(ls[0])ls[0].used=true}
 const rd=v=>Math.round(v*2)/2,cx=[],cy=[],addC=(a,v,p)=>a.push({v:rd(v),p});
 obs.forEach(o=>{if(o.kind==='out')return;if(o.kind==='head'){addC(cy,o.y+o.h,1);for(let i=0;i<6;i++)addC(cy,o.y+o.h+OF+SP*i,0);return}
  [[o.x,-1],[o.x+o.w,1]].forEach(([v,s])=>{addC(cx,v,1);for(let i=0;i<6;i++)addC(cx,v+s*(OF+SP*i),0)});
  [[o.y,-1],[o.y+o.h,1]].forEach(([v,s])=>{addC(cy,v,1);for(let i=0;i<6;i++)addC(cy,v+s*(OF+SP*i),0)})});
 Object.values(ports).forEach(l=>l.forEach(p=>{addC(cx,p.x,2);addC(cy,p.y,2)}));
 const MG=v3?9:6,merge=a=>{a.sort((x,y)=>x.v-y.v||y.p-x.p);const out=[];for(const c of a){const l=out[out.length-1];if(l&&c.v-l.v<0.01){l.p=Math.max(l.p,c.p);continue}if(l&&c.v-l.v<MG){if(c.p===0)continue;if(l.p===0){out[out.length-1]=c;continue}}out.push(c)}return out.map(c=>c.v)};
 const xmin=entryKeys.length?0:fx+6,xmax=exitKeys.length?W:fx+fw-6,ymin=4,ymax=fy+fh-6;
 const X=merge(cx).filter(v=>v>=xmin&&v<=xmax),Y=merge(cy).filter(v=>v>=ymin&&v<=ymax);
 const nx=X.length,ny=Y.length,NN=nx*ny;if(!NN)return obs;
 const xi=new Map(X.map((v,i)=>[v,i])),yi=new Map(Y.map((v,i)=>[v,i]));
 Object.values(ports).forEach(l=>l.forEach(p=>{const a=xi.get(rd(p.x)),b=yi.get(rd(p.y));p.n=a==null||b==null?null:b*nx+a}));
 const blk=new Uint8Array(NN);
 for(let j=0;j<ny;j++)for(let i=0;i<nx;i++){const x=X[i],y=Y[j];let b=0;for(const o of obs){if(x>=o.x-.01&&x<=o.x+o.w+.01&&y>=o.y-.01&&y<=o.y+o.h+.01){b=1;break}if(x>o.x-9&&x<o.x+o.w+9&&y>o.y-9&&y<o.y+o.h+9)b=2}if(!b&&y>fy&&y<fy+fh&&(Math.abs(x-fx)<9||Math.abs(x-fx-fw)<9))b=2;blk[j*nx+i]=b}
 const oH=new Uint8Array(NN),oV=new Uint8Array(NN);
 const DX=[1,0,-1,0],DY=[0,1,0,-1],OUT={r:0,b:1,l:2,t:3},BEND=v3?58:v4?32:26,CROSS=v3?130:110,HUG=14;
 const search=(sp,tp,js,jt)=>{
  const tmap=new Map();tp.forEach(p=>{if(!p.used&&p.n!=null)tmap.set(p.n,p)});if(!tmap.size&&!(jt&&jt.size))return null;
  let bx0=Infinity,by0=Infinity,bx1=-Infinity,by1=-Infinity;const ext=(x,y)=>{bx0=Math.min(bx0,x);bx1=Math.max(bx1,x);by0=Math.min(by0,y);by1=Math.max(by1,y)};tp.forEach(p=>ext(p.x,p.y));if(jt)jt.forEach((v,n)=>ext(X[n%nx],Y[(n/nx)|0]));
  const hf=n=>{const x=X[n%nx],y=Y[(n/nx)|0];return Math.max(0,bx0-x,x-bx1)+Math.max(0,by0-y,y-by1)};
  const g=new Float32Array(NN*4).fill(Infinity),pr=new Int32Array(NN*4).fill(-1),hp=[];
  const push=(s,f)=>{hp.push([f,s]);let i=hp.length-1;while(i>0){const q=(i-1)>>1;if(hp[q][0]<=hp[i][0])break;const t=hp[q];hp[q]=hp[i];hp[i]=t;i=q}};
  const pop=()=>{const top=hp[0],last=hp.pop();if(hp.length){hp[0]=last;let i=0;for(;;){const l=2*i+1,r=l+1;let m=i;if(l<hp.length&&hp[l][0]<hp[m][0])m=l;if(r<hp.length&&hp[r][0]<hp[m][0])m=r;if(m===i)break;const t=hp[m];hp[m]=hp[i];hp[i]=t;i=m}}return top};
  sp.forEach(p=>{if(p.used||p.n==null)return;const s=p.n*4+OUT[p.s];g[s]=0;push(s,hf(p.n))});
  if(js)js.forEach(j=>j.dirs.forEach(d=>{const s=j.n*4+d;g[s]=4;push(s,4+hf(j.n))}));
  let best=-1;
  while(hp.length){const [f,s]=pop();const n=s>>2,d=s&3,gc=g[s];if(f>gc+hf(n)+1e-3)continue;
   if(gc>4.5&&(tmap.has(n)||(jt&&jt.has(n)&&jt.get(n).has(d)))){best=s;break}
   const ix=n%nx,iy=(n/nx)|0;
   for(let nd=0;nd<4;nd++){if(nd===((d+2)&3))continue;const jx=ix+DX[nd],jy=iy+DY[nd];if(jx<0||jy<0||jx>=nx||jy>=ny)continue;const m=jy*nx+jx;
    const turn=nd!==d;if(turn&&(oH[n]||oV[n]||blk[n]===1))continue;
    const hz=!(nd&1);let c=gc+Math.abs(X[jx]-X[ix])+Math.abs(Y[jy]-Y[iy])+(turn?BEND:0);
    const tg=tmap.get(m),jn=jt&&jt.get(m);
    if(tg){if(nd!==((OUT[tg.s]+2)&3))continue}
    else if(jn&&jn.has(nd)){}
    else{if(blk[m]===1)continue;if(hz?oH[m]:oV[m])continue;if(hz?oV[m]:oH[m])c+=CROSS;if(blk[m]===2)c+=HUG}
    const s2=m*4+nd;if(c<g[s2]){g[s2]=c;pr[s2]=s;push(s2,c+(tg||(jn&&jn.has(nd))?0:hf(m)))}}}
  if(best<0)return null;const nodes=[];for(let s=best;s>=0;s=pr[s])nodes.push(s>>2);nodes.reverse();
  const tp2=tmap.get(nodes[nodes.length-1]),sp2=sp.find(p=>p.n===nodes[0]&&!p.used);
  return{nodes,cost:g[best],sp:js&&js.some(j=>j.n===nodes[0])&&!sp2?null:sp2,tp:tp2||null,joinS:!sp2,joinE:!tp2}};
 const mark=(nodes,v)=>{for(let i=0;i<nodes.length-1;i++){const a=nodes[i],b=nodes[i+1],arr=Math.abs(a-b)===1?oH:oV;arr[a]+=v;arr[b]+=v}};
 const cen=k=>[R[k].x+R[k].w/2,R[k].y+R[k].h/2],rank=e=>N[e.sk]&&N[e.to]?0:e.stub?1:2;
 const dist=e=>{const a=cen(e.sk),b=cen(e.to);return Math.abs(a[0]-b[0])+Math.abs(a[1]-b[1])};
 const order=edges.filter(e=>ports[e.sk]&&ports[e.to]).sort((a,b)=>rank(a)-rank(b)||dist(a)-dist(b));
 const res=new Map(),take=(e,r)=>{if(r.sp)r.sp.used=true;if(r.tp)r.tp.used=true;mark(r.nodes,1);res.set(e,r)};
 const cls=e=>(N[e.sk]&&N[e.to])?'n':'p',gIn=e=>bundle&&!e.stub?e.to+'|'+cls(e):null,gOut=e=>bundle&&!e.stub?e.sk+'|'+cls(e):null;
 const cntIn=new Map(),cntOut=new Map();order.forEach(e=>{const a=gIn(e),b=gOut(e);if(a)cntIn.set(a,(cntIn.get(a)||0)+1);if(b)cntOut.set(b,(cntOut.get(b)||0)+1)});
 const isHz=(ns,i)=>{const a=ns[i],b=ns[i+1]!=null?ns[i+1]:ns[i-1];return Math.abs(a-b)===1};
 const joins=(list,atEnd)=>{if(!list||!list.length)return null;const out=[];list.forEach(r=>{const ns=r.nodes,L=ns.length;let acc=0;const len=i=>Math.abs(X[ns[i]%nx]-X[ns[i-1]%nx])+Math.abs(Y[(ns[i]/nx)|0]-Y[(ns[i-1]/nx)|0]);const dist=new Array(L).fill(0);for(let i=1;i<L;i++)dist[i]=dist[i-1]+len(i);const tot=dist[L-1];
   for(let i=1;i<L-1;i++){const n=ns[i];if(oH[n]&&oV[n])continue;const fromEnd=atEnd?tot-dist[i]:dist[i];if(fromEnd<30)continue;if(atEnd?dist[i]<20:tot-dist[i]<20)continue;const h1=isHz(ns,i-1)&&Math.abs(ns[i]-ns[i-1])===1,h2=Math.abs(ns[i+1]-ns[i])===1;if(h1!==h2)continue;out.push({n,dirs:h1?[1,3]:[0,2],r})}});return out};
 order.forEach(e=>{const a=gIn(e),b=gOut(e);const inL=a&&cntIn.get(a)>1?[...res.entries()].filter(([x])=>gIn(x)===a).map(([,r])=>r):null,outL=b&&cntOut.get(b)>1?[...res.entries()].filter(([x])=>gOut(x)===b).map(([,r])=>r):null;
  const jtL=joins(inL,true),jsL=joins(outL,false);let jt=null;if(jtL&&jtL.length){jt=new Map();jtL.forEach(j=>{const arr=j.dirs.map(d=>(d+2)&3).concat(j.dirs);jt.set(j.n,new Set(arr));jt.get(j.n).r=j.r})}
  const r=search(ports[e.sk],ports[e.to],jsL&&jsL.length?jsL:null,jt);if(!r)return;
  if(r.joinE){r.trunkE=jt.get(r.nodes[r.nodes.length-1]).r}if(r.joinS){r.trunkS=jsL.find(j=>j.n===r.nodes[0]).r}take(e,r)});
 order.forEach(e=>{const old=res.get(e);if(!old)return;const a=gIn(e),b=gOut(e);if((a&&cntIn.get(a)>1)||(b&&cntOut.get(b)>1))return;mark(old.nodes,-1);old.sp.used=false;old.tp.used=false;const r=search(ports[e.sk],ports[e.to]);if(r&&r.cost<old.cost-.5)take(e,r);else take(e,old)});
 const fullOf=r=>{if(r.full)return r.full;let ns=r.nodes.slice();if(r.trunkE){const t=fullOf(r.trunkE),i=t.indexOf(ns[ns.length-1]);if(i>=0)ns=ns.concat(t.slice(i+1))}if(r.trunkS){const t=fullOf(r.trunkS),i=t.indexOf(ns[0]);if(i>=0)ns=t.slice(0,i).concat(ns)}return r.full=ns};
 const toPts=ns=>{const P=ns.map(n=>[X[n%nx],Y[(n/nx)|0]]),Q=[P[0]];for(let i=1;i<P.length-1;i++){const a=Q[Q.length-1],b=P[i],c=P[i+1];if((a[0]===b[0]&&b[0]===c[0])||(a[1]===b[1]&&b[1]===c[1]))continue;Q.push(b)}Q.push(P[P.length-1]);return Q};
 res.forEach((r,e)=>{e.pts=toPts(r.nodes);e.dots=[];e.joinE=!!r.trunkE;if(r.trunkE)e.dots.push(e.pts[e.pts.length-1]);if(r.trunkS)e.dots.push(e.pts[0]);e.fullPts=(r.trunkE||r.trunkS)?toPts(fullOf(r)):null});
 const VS=[];edges.forEach(e=>{const p=e.pts;if(!p)return;for(let i=0;i<p.length-1;i++)if(p[i][0]===p[i+1][0])VS.push({e,x:p[i][0],y0:Math.min(p[i][1],p[i+1][1]),y1:Math.max(p[i][1],p[i+1][1])})});
 const hopF=e=>(a,b)=>VS.filter(v=>v.e!==e&&v.x>Math.min(a[0],b[0])&&v.x<Math.max(a[0],b[0])&&a[1]>v.y0+1&&a[1]<v.y1-1).map(v=>v.x);
 if(v3){const ce=edges.filter(e=>e.pts&&N[e.sk]&&N[e.to]),sg=e=>e.pts.slice(1).map((p,i)=>[e.pts[i],p]);
  const near=(a,b)=>{for(const [p,q] of sg(a))for(const [u,w] of sg(b)){const ah=p[1]===q[1],bh=u[1]===w[1];if(ah===bh){const o=ah?Math.min(Math.max(p[0],q[0]),Math.max(u[0],w[0]))-Math.max(Math.min(p[0],q[0]),Math.min(u[0],w[0])):Math.min(Math.max(p[1],q[1]),Math.max(u[1],w[1]))-Math.max(Math.min(p[1],q[1]),Math.min(u[1],w[1]));if(o>8&&Math.abs(ah?p[1]-u[1]:p[0]-u[0])<40)return 3}else{const H=ah?[p,q]:[u,w],V=ah?[u,w]:[p,q];if(V[0][0]>Math.min(H[0][0],H[1][0])&&V[0][0]<Math.max(H[0][0],H[1][0])&&H[0][1]>Math.min(V[0][1],V[1][1])&&H[0][1]<Math.max(V[0][1],V[1][1]))return 2}}return a.sk===b.sk||a.to===b.to||a.sk===b.to||a.to===b.sk?1:0};
  const C=7,adj=new Map(ce.map(e=>[e,ce.filter(f=>f!==e).map(f=>[f,near(e,f)]).filter(x=>x[1])]));
  ce.slice().sort((a,b)=>adj.get(b).length-adj.get(a).length).forEach(e=>{const cost=new Array(C).fill(0);adj.get(e).forEach(([f,w])=>{if(f.ci!=null)cost[f.ci]+=w});let bi=0;for(let i=1;i<C;i++)if(cost[i]<cost[bi])bi=i;e.ci=bi})}
 const cut=p=>{if(!(v4||bundle)||p.length<2)return p;const a=p[p.length-2],b=p[p.length-1],L=Math.abs(b[0]-a[0])+Math.abs(b[1]-a[1]);if(L<16)return p;const q=p.slice(0,-1);q.push([b[0]-Math.sign(b[0]-a[0])*5,b[1]-Math.sign(b[1]-a[1])*5]);return q};
 edges.forEach(e=>{const p=e.pts;if(!p)return;e.d=e.joinE?orthoPathD(p.concat([p[p.length-1]]),hopF(e)):orthoPathD(cut(p),hopF(e));e.fullD=e.fullPts?orthoPathD(bundle?cut(e.fullPts):e.fullPts,hopF(e)):null;
  let tot=0;for(let i=0;i<p.length-1;i++)tot+=Math.abs(p[i+1][0]-p[i][0])+Math.abs(p[i+1][1]-p[i][1]);let h=tot/2;for(let i=0;i<p.length-1;i++){const L=Math.abs(p[i+1][0]-p[i][0])+Math.abs(p[i+1][1]-p[i][1]);if(h<=L){const t=L?h/L:0;e.mid=[p[i][0]+(p[i+1][0]-p[i][0])*t,p[i][1]+(p[i+1][1]-p[i][1])*t];break}h-=L}e.len=tot});
 return obs;
}
function orthoPathD(P,hops){const f=v=>Math.round(v*10)/10,pt=p=>f(p[0])+','+f(p[1]),n=P.length;
 const mv=(a,b,r)=>{const l=Math.hypot(b[0]-a[0],b[1]-a[1])||1;return[a[0]+(b[0]-a[0])/l*r,a[1]+(b[1]-a[1])/l*r]};
 const rad=P.map((p,i)=>{if(i===0||i===n-1)return 0;const l1=Math.hypot(p[0]-P[i-1][0],p[1]-P[i-1][1]),l2=Math.hypot(P[i+1][0]-p[0],P[i+1][1]-p[1]);return Math.max(0,Math.min(10,i===1?l1:l1/2,i===n-2?l2-8:l2/2))});
 let d='M'+pt(P[0]);
 for(let i=1;i<n;i++){const a=P[i-1],b=P[i],s=mv(a,b,rad[i-1]),e=mv(b,a,rad[i]);
  if(a[1]===b[1]&&hops){const dir=Math.sign(b[0]-a[0]);hops(a,b).filter(x=>(x-s[0])*dir>7&&(e[0]-x)*dir>7).sort((p,q)=>(p-q)*dir).forEach(x=>{d+=' L'+pt([x-4*dir,a[1]])+' A4,4 0 0 '+(dir>0?1:0)+' '+pt([x+4*dir,a[1]])})}
  d+=' L'+pt(e);if(i<n-1&&rad[i]>0)d+=' Q'+pt(b)+' '+pt(mv(b,P[i+1],rad[i]))}
 return d}
module.exports = { focusGeometry, orthoRoute, orthoPathD };
