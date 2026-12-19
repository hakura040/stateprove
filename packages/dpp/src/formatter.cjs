'use strict';
// Official canonical .dpp 1.0 formatter (`dpp fmt`) — deterministic 2-space indentation,
// preserves comments, and validates compilation before returning formatted output.
const { compileDpp } = require('./dpp-adapter.cjs');

function formatDpp(source, { indentSize = 2, check = false } = {}) {
  const raw = String(source || '').replace(/\r\n/g, '\n');
  if (check) {
    const r = compileDpp(raw);
    if (!r.ok) {
      const msg = (r.diagnostics || []).map((d) => d.message || d.code).join(' | ');
      throw new Error('Cannot format invalid .dpp source: ' + msg);
    }
  }

  const lines = raw.split('\n');
  const out = [];
  let depth = 0;
  let inBlockComment = false;
  let prevBlank = false;

  for (const line of lines) {
    const trimmed = line.trim();
    if (!trimmed) {
      if (out.length && !prevBlank) {
        out.push('');
        prevBlank = true;
      }
      continue;
    }
    prevBlank = false;

    // the line in pieces: code, string literals and comments (a block comment may begin or end inside the line). Only the code is
    // touched (whitespace, { }) and only its braces count (before: the spaces inside a string were squeezed, "a  {  b" became "a { b",
    // and a /* { */ in the middle of a line moved the indentation of every line after it)
    const segs = [];
    let i = 0, code = '';
    const flush = () => { if (code) { segs.push({ t: 'code', s: code }); code = ''; } };
    while (i < trimmed.length) {
      if (inBlockComment) {
        const end = trimmed.indexOf('*/', i);
        flush();
        if (end < 0) { segs.push({ t: 'comment', s: trimmed.slice(i) }); i = trimmed.length; }
        else { segs.push({ t: 'comment', s: trimmed.slice(i, end + 2) }); i = end + 2; inBlockComment = false; }
        continue;
      }
      const ch = trimmed[i];
      if (ch === '"') {
        let j = i + 1;
        while (j < trimmed.length && trimmed[j] !== '"') j += trimmed[j] === '\\' ? 2 : 1;
        flush(); segs.push({ t: 'str', s: trimmed.slice(i, Math.min(j + 1, trimmed.length)) }); i = j + 1; continue;
      }
      if (ch === '/' && trimmed[i + 1] === '/') { flush(); segs.push({ t: 'line', s: trimmed.slice(i) }); i = trimmed.length; continue; }
      if (ch === '/' && trimmed[i + 1] === '*') { inBlockComment = true; flush(); segs.push({ t: 'comment', s: '/*' }); i += 2; continue; }
      code += ch; i++;
    }
    flush();

    const onlyComment = segs.every((g) => g.t === 'comment' || g.t === 'line');
    if (onlyComment) { out.push(' '.repeat(depth * indentSize) + trimmed); continue; }

    let opens = 0, closes = 0;
    for (const g of segs) if (g.t === 'code') for (const c of g.s) { if (c === '{') opens++; else if (c === '}') closes++; }

    let text = '';
    for (const g of segs) {
      if (g.t === 'code') text += g.s.replace(/\s+/g, ' ').replace(/\{\s*\}/g, '{ }');
      else if (g.t === 'line') text = text.trimEnd() + (text.trim() ? '  ' : '') + g.s.trim();
      else text += g.s;
    }
    text = text.trim();

    // closing braces at the start of the line dedent it
    let leadClose = 0;
    while (leadClose < text.length && text[leadClose] === '}') leadClose++;
    const lineDepth = Math.max(0, depth - leadClose);
    out.push(' '.repeat(lineDepth * indentSize) + text);
    depth = Math.max(0, depth + opens - closes);
  }

  while (out.length && out[out.length - 1] === '') out.pop();
  return out.join('\n') + '\n';
}

module.exports = { formatDpp };
