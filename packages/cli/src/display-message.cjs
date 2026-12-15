'use strict';

// This factory is also embedded in the offline Playground. Match only complete
// diagnostic templates. No source text, user values or replacement syntax is evaluated.
function createDisplay(catalog) {
  const exact = new Map(), patterns = [];
  for (const [key, english] of Object.entries(catalog)) {
    const parts = key.split(/\{\d+\}/);
    if (parts.length === 1) exact.set(key,english);
    else patterns.push({ parts, english, specificity: parts.join('').length });
  }
  patterns.sort((a,b)=>b.specificity-a.specificity);
  function translate(text, depth) {
    if (exact.has(text)) return exact.get(text);
    if (depth >= 4 || !/[ぁ-龠]/.test(text)) return text;
    // Literal delimiters keep matching linear even on long malformed inputs.
    next: for (const {parts,english} of patterns) {
      if (!text.startsWith(parts[0]) || !text.endsWith(parts.at(-1))) continue;
      let cursor = parts[0].length;
      const args = [];
      for (let i=1;i<parts.length;i++) {
        const end = i===parts.length-1 ? text.length-parts[i].length : text.indexOf(parts[i],cursor);
        if (end<cursor) continue next;
        args.push(text.slice(cursor,end));
        cursor=end+parts[i].length;
      }
      // These slots contain other compiler phrases, not arbitrary model values.
      if (['Expected {0}, found {1}.','Expected {0}.','{0} requires {1}, got {2}.',
           'Use interrupt, high, normal or low for priority{0}.'].includes(english))
        args[0]=translate(args[0],depth+1);
      if (english==='Cannot evaluate the invariant in {0}: {1}.' ||
          english==='Cannot evaluate the invariant in {0}: {1}' ||
          english==='Replace the full-width character "{0}" with {1}.')
        args[1]=translate(args[1],depth+1);
      return english.replace(/\{(\d+)\}/g,(_,i)=>args[i]);
    }
    return text;
  }
  return (text,lang)=>lang==='en' && typeof text==='string' ? translate(text,0) : text;
}
module.exports=createDisplay(require('./diagnostics-en.json'));
module.exports.createDisplay=createDisplay;
