// Inlined by build-playground.cjs before any sample, draft or URL is read.
module.exports = function createLanguage(messages) {
  const selector = document.getElementById('language');
  const storageKey = 'stateprove.language';
  const valid = s => s === 'en' || s === 'ja';
  let lang = new URLSearchParams(location.search).get('lang');
  if (!valid(lang)) {
    try { lang = localStorage.getItem(storageKey); } catch {}
  }
  if (!valid(lang)) lang = /^ja\b/i.test(navigator.language) ? 'ja' : 'en';
  const patterns = Object.keys(messages).sort((a,b)=>b.length-a.length)
    .map(s=>s.replace(/[.*+?^${}()|[\]\\]/g,'\\$&'));
  const pattern = new RegExp(patterns.join('|'),'g');
  const literal = s => lang === 'ja' ? s : s.replace(pattern,key=>messages[key]);
  // Translate literal segments only. Never rewrite interpolated model data.
  function ui(parts,...values) {
    if (typeof parts === 'string') return literal(parts);
    return parts.reduce((out,s,i)=>out+(i ? values[i-1] : '')+literal(s),'');
  }
  const bindings = [];
  const bind = (text,set) => {
    if (/[ぁ-龠]/.test(text)) bindings.push(()=>set(literal(text)));
  };
  const walker = document.createTreeWalker(document.body,NodeFilter.SHOW_TEXT);
  for (let node=walker.nextNode();node;node=walker.nextNode()) {
    if (node.parentElement.closest('script,style,textarea')) continue;
    bind(node.data,value=>{node.data=value;});
  }
  for (const el of document.querySelectorAll('[title],[placeholder],[aria-label]')) {
    for (const name of ['title','placeholder','aria-label']) {
      if (el.hasAttribute(name)) bind(el.getAttribute(name),value=>el.setAttribute(name,value));
    }
  }
  bind(document.title,value=>{document.title=value;});
  function apply() {
    selector.value=lang;
    document.documentElement.lang=lang;
    for (const update of bindings) update();
  }
  apply();
  return {ui, change(refresh) {
    selector.addEventListener('change',()=>{
      if (!valid(selector.value)) return;
      lang=selector.value;
      try { localStorage.setItem(storageKey,lang); } catch {}
      try {
        const url=new URL(location.href);
        url.searchParams.set('lang',lang);
        history.replaceState(history.state,'',url);
      } catch {}
      apply();
      refresh();
    });
  }};
};
