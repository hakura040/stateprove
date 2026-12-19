'use strict';
// Zero-dependency W3C SCXML -> .dpp 1.0 importer (Phase 3 ecosystem adapter).

function sanitizeIdent(raw, fallback = 'S') {
  const s = String(raw || '').replace(/[^A-Za-z0-9_]/g, '_');
  if (!s) return fallback;
  return /^[0-9]/.test(s) ? fallback + '_' + s : s;
}

function parseAttrs(str) {
  const attrs = {};
  const re = /([A-Za-z_][A-Za-z0-9_:-]*)\s*=\s*(?:"([^"]*)"|'([^']*)')/g;
  let m;
  while ((m = re.exec(str))) {
    attrs[m[1]] = m[2] !== undefined ? m[2] : m[3];
  }
  return attrs;
}

function parseXmlNodes(xml) {
  const clean = String(xml || '').replace(/<\?[\s\S]*?\?>/g, '').replace(/<!--[\s\S]*?-->/g, '');
  const root = { tag: '#root', attrs: {}, children: [] };
  const stack = [root];
  // the attributes may hold > inside their quotes (cond="x > 0"): a quoted value is skipped whole (before: [^>]* cut the tag there,
  // the target was lost and the rest of the document nested wrongly)
  const tagRe = /<(\/?)([A-Za-z_][A-Za-z0-9_:.-]*)((?:"[^"]*"|'[^']*'|[^'">])*?)(\/?)>/g;
  let m;
  while ((m = tagRe.exec(clean))) {
    const [, closing, tag, attrStr, selfClose] = m;
    if (closing) {
      if (stack.length > 1) stack.pop();
    } else {
      const node = { tag: tag.toLowerCase(), attrs: parseAttrs(attrStr), children: [] };
      stack[stack.length - 1].children.push(node);
      if (!selfClose) stack.push(node);
    }
  }
  return root;
}

// the initial state given by an <initial><transition target="..."/></initial> child (W3C SCXML 3.6), the form the initial attribute
// abbreviates (before: ignored, and the first child state was taken — another machine)
function initialChild(node) {
  const init = node.children.find((c) => c.tag === 'initial');
  if (!init) return null;
  const tr = init.children.find((c) => c.tag === 'transition');
  const targets = String((tr && tr.attrs.target) || '').trim().split(/\s+/).filter(Boolean);
  if (targets.length !== 1) throw new Error('Unsupported SCXML: an <initial> without exactly one target');
  return sanitizeIdent(targets[0]);
}

function scxmlToDpp(xmlText, { modelName } = {}) {
  const tree = parseXmlNodes(xmlText);
  const scxml = tree.children.find((c) => c.tag === 'scxml');
  if (!scxml) throw new Error('Invalid SCXML: missing <scxml> root element');

  const name = sanitizeIdent(scxml.attrs.name || modelName || 'ScxmlModel', 'ScxmlModel');
  const statesByShort = new Map();
  const events = new Set();
  const rawTransitions = [];

  function walkState(node, parentPath) {
    const id = sanitizeIdent(node.attrs.id || 'State', 'S');
    const fullPath = parentPath ? `${parentPath}.${id}` : id;
    // two states whose ids become one name (a-b and a_b, or no id) would make every target ambiguous: refused (before: the last won)
    if (statesByShort.has(id)) throw new Error('Unsupported SCXML: two states named ' + id + ' after sanitizing (' + JSON.stringify(node.attrs.id || '') + ')');
    statesByShort.set(id, fullPath);
    // <parallel> and <history> have no .dpp form here: refused (before: dropped with their subtree, and a target in them did not compile)
    for (const c of node.children) if (c.tag === 'parallel' || c.tag === 'history') throw new Error('Unsupported SCXML: <' + c.tag + '> in ' + (node.attrs.id || 'the document'));
    const childStates = node.children.filter((c) => c.tag === 'state' || c.tag === 'final');
    const initialAttr = node.attrs.initial ? sanitizeIdent(node.attrs.initial) : (initialChild(node) || (childStates[0] ? sanitizeIdent(childStates[0].attrs.id) : null));

    for (const tr of node.children.filter((c) => c.tag === 'transition')) {
      // a guard is an expression of the SCXML data model, which .dpp cannot take as it is: refused rather than dropped (before: the
      // transition was taken without its guard, another machine)
      if (tr.attrs.cond !== undefined) throw new Error('Unsupported SCXML: the transition of ' + (node.attrs.id || '?') + ' has cond="' + tr.attrs.cond + '" (guards are not converted)');
      const targets = String(tr.attrs.target || '').trim().split(/\s+/).filter(Boolean);
      if (targets.length > 1) throw new Error('Unsupported SCXML: a transition with several targets (' + tr.attrs.target + ')');
      // event="a b" is a transition on a and one on b (before: one event a_b)
      const evs = tr.attrs.event ? String(tr.attrs.event).trim().split(/\s+/).filter(Boolean).map((e) => sanitizeIdent(e, 'EV')) : ['auto'];
      for (const ev of evs) {
        if (ev !== 'auto') events.add(ev);
        rawTransitions.push({ source: fullPath, trigger: ev, targetRaw: targets.length ? sanitizeIdent(targets[0]) : null });
      }
    }

    return {
      id,
      fullPath,
      initial: childStates.length ? initialAttr : null,
      children: childStates.map((c) => walkState(c, fullPath)),
    };
  }

  for (const c of scxml.children) if (c.tag === 'parallel' || c.tag === 'history') throw new Error('Unsupported SCXML: <' + c.tag + '> at the top level');
  const topStates = scxml.children
    .filter((c) => c.tag === 'state' || c.tag === 'final')
    .map((c) => walkState(c, ''));

  if (!topStates.length) throw new Error('Invalid SCXML: no <state> elements found');
  const topInitial = scxml.attrs.initial ? sanitizeIdent(scxml.attrs.initial) : topStates[0].id;

  const lines = ['language dpp 1.0;', '', `model ${name} {`];
  for (const e of events) lines.push(`  event ${e};`);
  lines.push(`  initial ${topInitial};`);

  function emitState(st, indent) {
    if (!st.children.length) {
      lines.push(`${indent}state ${st.id} { }`);
      return;
    }
    lines.push(`${indent}state ${st.id} {`);
    if (st.initial) lines.push(`${indent}  initial ${st.initial};`);
    for (const c of st.children) emitState(c, indent + '  ');
    lines.push(`${indent}}`);
  }
  for (const st of topStates) emitState(st, '  ');

  rawTransitions.forEach((t, idx) => {
    const targetPath = t.targetRaw ? (statesByShort.get(t.targetRaw) || t.targetRaw) : null;
    if (targetPath) {
      lines.push(`  transition T${idx} from ${t.source} on ${t.trigger} external to ${targetPath} priority normal { }`);
    } else {
      lines.push(`  transition T${idx} from ${t.source} on ${t.trigger} internal priority normal { }`);
    }
  });

  lines.push('}', '');
  return lines.join('\n');
}

module.exports = { scxmlToDpp };
