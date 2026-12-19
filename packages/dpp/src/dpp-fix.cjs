'use strict';
// .dpp 1.0 typo fixer, diagnostic suggestion engine, and automatic repair.
// Ported from StateModelLab (SML) dpp-api.js (didYouMean, situationalFix, fixFor, patchFor, autoFix).
const { compileDpp } = require('./dpp-adapter.cjs');

const DPP_RESERVED = new Set([
  'language', 'model', 'enum', 'input', 'var', 'const', 'event', 'initial', 'state',
  'timer', 'entry', 'exit', 'invariant', 'transition', 'from', 'on', 'external', 'internal',
  'to', 'priority', 'guard', 'action', 'start', 'for', 'cancel', 'auto', 'timeout',
  'interrupt', 'high', 'normal', 'low', 'true', 'false', 'AND', 'OR', 'XOR', 'NOT',
  'bool', 'int', 'real', 'string', 'duration', 'PI',
]);

const JA_TERMS = [
  ['モデル宣言', 'a model declaration (enum / input / var / const / event / initial / state / transition)'],
  ['stateメンバー', 'a state member (initial / state / timer / entry / exit / invariant)'],
  ['識別子', 'an identifier'],
  ['式', 'an expression'],
  ['型', 'a type'],
  ['言語版', 'language version 1.0'],
];

function editDistance(a, b) {
  a = String(a);
  b = String(b);
  if (Math.abs(a.length - b.length) > 3) return 9;
  const d = Array.from({ length: a.length + 1 }, (_, i) => [i]);
  for (let j = 1; j <= b.length; j++) d[0][j] = j;
  for (let i = 1; i <= a.length; i++) {
    for (let j = 1; j <= b.length; j++) {
      d[i][j] = Math.min(
        d[i - 1][j] + 1,
        d[i][j - 1] + 1,
        d[i - 1][j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1)
      );
    }
  }
  return d[a.length][b.length];
}

// Best candidate: exact case-insensitive, then unique dot-suffix (Low -> Running.Low), then edit distance <= 2
function didYouMean(word, cands) {
  const w = String(word || '');
  if (!w) return null;
  const lc = w.toLowerCase();
  const list = [...new Set(cands || [])].filter((c) => c && c !== w);
  const hit = list.find((c) => c.toLowerCase() === lc);
  if (hit) return hit;
  const suf = list.filter((c) => c.toLowerCase().endsWith('.' + lc));
  if (suf.length === 1) return suf[0];
  let best = null;
  let bd = 3;
  for (const c of list) {
    const dd = editDistance(lc, c.toLowerCase());
    if (dd < bd && dd <= Math.max(1, Math.min(2, Math.floor(c.length / 3) + 1))) {
      bd = dd;
      best = c;
    }
  }
  return best;
}

function lineInfo(src, off) {
  off = Math.max(0, Math.min(off || 0, src.length));
  const s = src.lastIndexOf('\n', off - 1) + 1;
  let e = src.indexOf('\n', off);
  if (e < 0) e = src.length;
  const line = src.slice(0, s).split('\n').length;
  const column = off - s + 1;
  return { start: s, end: e, text: src.slice(s, e).replace(/\r$/, ''), line, column };
}

function applyEdits(src, edits) {
  for (const x of [...edits].sort((a, b) => b.start - a.start)) {
    src = src.slice(0, x.start) + x.text + src.slice(x.end);
  }
  return src;
}

// comments and the insides of strings blanked, in one pass from the left so that whichever begins first wins (before: three passes, and
// the // of "http://x" blanked the rest of its line as a comment)
function maskSrc(src) {
  return src.replace(/\/\*[\s\S]*?(?:\*\/|$)|\/\/[^\n]*|"(?:[^"\\\n]|\\.)*"/g, (m) => (m[0] === '"' ? '"' + ' '.repeat(Math.max(0, m.length - 2)) + '"' : m.replace(/[^\n]/g, ' ')));
}

function matchBrace(m, open) {
  let d = 0;
  for (let i = open; i < m.length; i++) {
    if (m[i] === '{') d++;
    else if (m[i] === '}') {
      d--;
      if (!d) return i;
    }
  }
  return -1;
}

function statePathAt(m, off) {
  const stack = [];
  let depth = 0;
  const re = /\bstate\s+([A-Za-z_]\w*)\s*\{|\{|\}/g;
  let x;
  while ((x = re.exec(m)) && x.index < off) {
    if (x[1]) { stack.push({ name: x[1], depth }); depth++; }
    else if (x[0] === '{') depth++;
    else {
      depth--;
      while (stack.length && stack[stack.length - 1].depth >= depth) stack.pop();
    }
  }
  return stack.map((q) => q.name).join('.');
}

function removal(src, start, end) {
  let a = start;
  let b = end;
  while (a > 0 && /[ \t]/.test(src[a - 1])) a--;
  while (b < src.length && /[ \t]/.test(src[b])) b++;
  const lineStart = a === 0 || src[a - 1] === '\n';
  const lineEnd = b >= src.length || src[b] === '\n' || src[b] === '\r';
  if (lineStart && lineEnd) {
    if (src[b] === '\r') b++;
    if (src[b] === '\n') b++;
    return { start: a, end: b, text: '' };
  }
  return { start, end, text: '' };
}

function transitionText(src, s) {
  const open = src.indexOf('{', s);
  if (open < 0) return null;
  let depth = 0;
  for (let i = open; i < src.length; i++) {
    if (src[i] === '{') depth++;
    else if (src[i] === '}') {
      depth--;
      if (!depth) {
        const t = src.slice(s, i + 1).replace(/\s+/g, ' ').trim();
        return t.length <= 400 ? t : null;
      }
    }
  }
  return null;
}

function declaredNames(src) {
  const out = { all: [], events: [], states: [], values: [], enums: {}, timers: [], timerOwner: {} };
  const strip = src.replace(/\/\*[\s\S]*?\*\//g, ' ').replace(/\/\/[^\n]*/g, ' ');
  for (const m of strip.matchAll(/\b(event)\s+([A-Za-z_]\w*)/g)) out.events.push(m[2]);
  for (const m of strip.matchAll(/\b(var|input|const)\s+([A-Za-z_]\w*)/g)) out.values.push(m[2]);
  for (const m of strip.matchAll(/\benum\s+([A-Za-z_]\w*)\s*\{([^}]*)\}/g)) {
    out.enums[m[1]] = m[2].split(/[;,\s]+/).filter(Boolean);
  }
  for (const m of strip.matchAll(/\btimer\s+([A-Za-z_]\w*)/g)) out.timers.push(m[1]);
  const stack = [];
  let depth = 0;
  const re = /\bstate\s+([A-Za-z_]\w*)\s*\{|\btimer\s+([A-Za-z_]\w*)\s*;|\{|\}/g;
  let m;
  while ((m = re.exec(strip))) {
    if (m[2]) {
      (out.timerOwner[m[2]] = out.timerOwner[m[2]] || []).push(stack.map((s) => s.name).join('.'));
    } else if (m[1]) {
      stack.push({ name: m[1], depth });
      depth++;
      out.states.push(stack.map((s) => s.name).join('.'));
    } else if (m[0] === '{') depth++;
    else {
      depth--;
      while (stack.length && stack[stack.length - 1].depth >= depth) stack.pop();
    }
  }
  out.all = [...out.events, ...out.values, ...out.timers, ...out.states, ...Object.keys(out.enums)];
  return out;
}

function hoistTransitions(src) {
  const m = maskSrc(src);
  const moves = [];
  const re = /\btransition\b/g;
  let x;
  while ((x = re.exec(m))) {
    const owner = statePathAt(m, x.index);
    if (!owner) continue;
    const open = m.indexOf('{', x.index);
    const semi = m.indexOf(';', x.index);
    let end;
    if (open >= 0 && (semi < 0 || open < semi)) {
      const c = matchBrace(m, open);
      if (c < 0) return null;
      end = c + 1;
    } else if (semi >= 0) end = semi + 1;
    else return null;
    moves.push({ start: x.index, end, text: src.slice(x.index, end).replace(/\s+/g, ' ').trim(), owner });
    re.lastIndex = end;
  }
  if (!moves.length) return null;
  const last = m.replace(/\s+$/, '').length - 1;
  if (m[last] !== '}') return null;
  const ls = m.lastIndexOf('\n', last) + 1;
  const at = m.slice(ls, last).trim() === '' ? ls : last;
  const block = (at === last ? '\n' : '') + moves.map((t) => '  ' + t.text + '\n').join('');
  return {
    src: applyEdits(src, [...moves.map((t) => removal(src, t.start, t.end)), { start: at, end: at, text: block }]),
    moved: moves,
  };
}

function findStateBlock(m, stPath) {
  const re = /\bstate\s+([A-Za-z_]\w*)\s*\{/g;
  let x;
  while ((x = re.exec(m))) {
    const p = statePathAt(m, x.index);
    if ((p ? p + '.' : '') + x[1] === stPath) {
      const open = x.index + x[0].length - 1;
      return { open, close: matchBrace(m, open) };
    }
  }
  return null;
}

function declaredType(src, name) {
  const x = maskSrc(src).match(new RegExp('\\b(?:var|input|const)\\s+' + name + '\\s*:\\s*([A-Za-z_]\\w*)'));
  return x ? x[1] : null;
}

const padWord = (src, s, e, w) => (s > 0 && !/\s|\(/.test(src[s - 1]) ? ' ' : '') + w + (e < src.length && !/\s|\)/.test(src[e]) ? ' ' : '');
function prevTokenEnd(src, s) {
  const m = maskSrc(src);
  let i = s;
  while (i > 0 && /\s/.test(m[i - 1])) i--;
  return i;
}

function spanOf(d) {
  if (d.span && typeof d.span.start === 'number') {
    return { s: d.span.start, e: typeof d.span.end === 'number' ? d.span.end : d.span.start };
  }
  const s = d.startOffset || 0;
  return { s, e: Math.max(s, d.endOffset || s) };
}

function situationalFix(d, src) {
  const { s, e } = spanOf(d);
  const tok = src.slice(s, Math.max(s + 1, e));
  const ch = src[s] || '';
  const before = src.slice(Math.max(0, s - 60), s);
  const after = src.slice(s, s + 40);
  const lineBefore = before.split(/\r\n|\n|\r/).pop();
  const msg = String(d.message || '');
  const R = (fix, extra) => Object.assign({ fix }, extra || {});

  if (d.code === 'LEX_INVALID_TOKEN') {
    if (ch === '`') return R('Markdown のコードフェンス（```）を削除してください。');
    if (ch === '&' || ch === '|') return R('論理演算子には && / || ではなく大文字の AND / OR を使用してください。');
    if (ch === '!') return /^!=/.test(after) ? R('"!=" は有効です。直前の文字を確認してください。') : R('論理否定には ! ではなく大文字の NOT を使用してください。');
    if (ch === "'") return R('文字列リテラルは二重引用符 "text" を使用してください。');
    if (/[“”‘’]/.test(ch)) return R('全角・装飾引用符を ASCII の " に置き換えてください。');
    if (ch === '#') return R('コメントは // または /* ... */ を使用してください。');
    if (ch === '[' || ch === ']') return R('ガードは遷移ボディ内に { guard <expr>; } 形式で記述してください（[ ] は不要）。');
    if (ch === '\\') return R('文字列外に \\n を書かず実際の改行を使用してください。');
    if (/[\u00b5\u03bc]/.test(ch) && /\d$/.test(before) && src[s + 1] === 's') return R('マイクロ秒は "us"（例: 60us）で記述してください。');
    if (/[！-～　-〿]/.test(ch)) {
      const ascii = ch === '　' ? '半角スペース' : String.fromCharCode(ch.charCodeAt(0) - 0xFEE0);
      return R(`全角文字 "${ch}" を半角（${ascii}）に置き換えてください。`);
    }
    if (/\d/.test(ch) || /^\d/.test(tok)) return R('duration には単位（500ms, 2s, 1min）、real には小数点前後の数字（0.5）が必要です。');
    return null;
  }

  if (d.code === 'NAME_UNDEFINED') {
    const nm = (msg.match(/([A-Za-z_][\w.]*)\s*は(?:宣言|未定義)/) || [])[1] || tok.trim();
    if (!nm) return null;
    const D = declaredNames(src);
    if (/^(TRUE|True|YES|Yes|yes|on|ON)$/.test(nm)) return R('真偽値リテラルは小文字の true / false です。', { didYouMean: 'true' });
    if (/^(FALSE|False|NO|No|no|off|OFF)$/.test(nm)) return R('真偽値リテラルは小文字の true / false です。', { didYouMean: 'false' });
    if (/^(null|NULL|nil|None|undefined)$/.test(nm)) return R('.dpp には null がありません。型に応じた値（0, 0.0, false, "", Enum.Member）を使用してください。');
    if (nm === 'else') return R('else はありません。逆条件の guard を持つ別遷移を記述してください。');
    for (const [en, mem] of Object.entries(D.enums)) {
      if (mem.includes(nm)) return R(`enum 値は完全修飾名で記述してください: ${en}.${nm}`, { didYouMean: `${en}.${nm}` });
    }
    if (/タイマー/.test(msg)) {
      const tn = nm.split('.').pop();
      const owners = (D.timerOwner[tn] || []).filter(Boolean);
      if (owners.length === 1) return R(`タイマーは所有状態からの完全パスで指定してください: ${owners[0]}.${tn}`, { didYouMean: `${owners[0]}.${tn}` });
      if (owners.length > 1) return R(`複数の状態にタイマー ${tn} があります: ${owners.map((o) => `${o}.${tn}`).join(', ')}`);
    }
    const pool = /イベント/.test(msg) ? D.events : D.all;
    const sug = didYouMean(nm, pool);
    if (sug) return R(`もしかして "${sug}" ですか？（識別子は大文字・小文字を区別します）`, { didYouMean: sug });
    return R(`先に宣言するか（var ${nm}: <type> = <literal>; / event ${nm}; / state ${nm} {}）、スペルを確認してください。`);
  }

  if (d.code === 'PARSE_EXPECTED_TOKEN' || d.code === 'PARSE_UNEXPECTED_TOKEN') {
    const foundWord = (msg.match(/"([^"]*)"\s*が見つかりました/) || [])[1];
    const expected = (msg.match(/^(.*?)\s*が必要/) || [])[1] || '';
    if (/^"language"/.test(expected) || /言語版/.test(msg)) {
      return R('ファイル先頭に "language dpp 1.0;" を記述してください。');
    }
    if (foundWord === '+' && /^\+[=+]/.test(after)) return R('+= / ++ は使えません。x = x + 1; と書いてください。');
    if (foundWord === '-' && /^-[=-]/.test(after)) return R('-= / -- は使えません。x = x - 1; と書いてください。');
    if (/^(and|or|not|xor)$/.test(foundWord || '')) return R('論理演算子は大文字です: AND, OR, XOR, NOT', { didYouMean: foundWord.toUpperCase() });
    if (foundWord === '=' && /\bguard\b[^;{}]*$/.test(before)) return R('guard 内の比較は == です（= は代入専用）。', { didYouMean: '==' });
    if (foundWord === '>' && /<\s*$/.test(before)) return R('不等号は != です（<> は使えません）。', { didYouMean: '!=' });
    if (/priority/.test(expected) && foundWord === 'to') return R('internal 遷移には to を付けられません（状態遷移する場合は external to を使用）。');
    if (/^"to"/.test(expected)) return R('external 遷移には遷移先が必要です: external to <StatePath>（状態を変えない場合は internal）。');
    if (/^"priority"/.test(expected)) return R('すべての遷移に priority interrupt|high|normal|low が必要です。');
    if (/^"\{"/.test(expected) && foundWord === ';') return R('遷移には空でもボディ {} が必要です。');
    if (/stateメンバー/.test(expected) && foundWord === 'transition') {
      const t = transitionText(src, s);
      return R('transition は state の中ではなく model 直下に記述してください。', t ? { moveToModelLevel: t } : undefined);
    }
    if (/^";"/.test(expected) && foundWord === ',') return R('区切り文字は "," ではなく ";" です（enum { A; B; }）。');
    if (/^";"/.test(expected) && /^(s|ms|us|min)$/.test(foundWord || '')) return R('数値と単位の間にスペースを入れないでください（例: 2s, 500ms）。');
    if (/^"\}"/.test(expected) && foundWord === 'guard') return R('guard は action より前に記述してください: { guard ...; action { ... } }');
    if (/^";"/.test(expected) && foundWord === '}') return R('すべての文・宣言の末尾に ";" が必要です（} の直前も含む）。');
    if (foundWord === ';' && /(モデル宣言|stateメンバー)/.test(expected) && /\}\s*$/.test(before)) {
      return R('} の直後の不要な ";" を削除してください。');
    }
    let exEn = expected;
    for (const [ja, en] of JA_TERMS) exEn = exEn.split(ja).join(en);
    return R(`${exEn} が必要です。`);
  }

  if (d.code === 'TYPE_MISMATCH' && /duration/.test(msg) && /int/.test(msg)) {
    return R('duration には単位（2000ms や 2s）を付けてください。');
  }
  if (d.code === 'TYPE_OPERATOR_UNSUPPORTED' && /realとint|intとreal/.test(msg)) {
    const lit = (src.slice(s, e).match(/(?<![\d.])\d+(?![\d.]|ms|s|us|min)/) || [])[0];
    return R(lit ? `リテラルを real として ${lit}.0 にするか、to_real(...) で変換してください。` : 'int と real の混在には to_real(<int式>) を使用してください。');
  }
  if (d.code === 'MODEL_SOURCE_INVALID' || d.code === 'MODEL_TARGET_INVALID') {
    const nm = (msg.match(/(?:Source|Target|ターゲット)\s*([\w.]+)/) || [])[1];
    const D = declaredNames(src);
    const sug = nm ? didYouMean(nm, D.states) : null;
    if (sug) return R(`もしかして "${sug}" ですか？（状態パスはトップレベルからの完全パスです）`, { didYouMean: sug });
  }
  if (d.code === 'MODEL_PRIORITY_INVALID' || /Priority\s+\S+\s*は無効/.test(msg)) {
    const w0 = (msg.match(/Priority\s+(\S+)/) || [])[1];
    const sug = w0 ? didYouMean(w0, ['interrupt', 'high', 'normal', 'low']) : null;
    return R(`priority は interrupt / high / normal / low のいずれかです${sug ? `（もしかして "${sug}"？）` : ''}。`, sug ? { didYouMean: sug } : undefined);
  }
  return null;
}

function fixFor(d, src) {
  const { s, e } = spanOf(d);
  const msg = String(d.message || '');
  const ch = src[s] || '';
  const before = src.slice(0, s);
  const after = src.slice(s);
  const lineBefore = before.slice(before.lastIndexOf('\n') + 1);
  const foundWord = (msg.match(/"([^"]*)"\s*が見つかりました/) || [])[1];
  const expected = (msg.match(/^(.*?)\s*が必要/) || [])[1] || '';
  const E = (start, end, text) => ({ start, end, text });
  const R = (edits, why, safe) => ({ edits, why, safe: safe !== false });

  if (d.code === 'MODEL_PRIORITY_INVALID' || /Priority\s+\S+\s*は無効/.test(msg)) {
    const w0 = (msg.match(/Priority\s+(\S+)/) || [])[1];
    if (!w0) return null;
    const at = src.indexOf(w0, Math.max(0, s - 5));
    if (at < 0) return null;
    const map = { medium: 'normal', mid: 'normal', middle: 'normal', default: 'normal', urgent: 'interrupt', critical: 'interrupt', highest: 'interrupt', lowest: 'low', HIGH: 'high', LOW: 'low', NORMAL: 'normal', Normal: 'normal', High: 'high', Low: 'low' };
    const v = map[w0] || didYouMean(w0, ['interrupt', 'high', 'normal', 'low']);
    return v ? R([E(at, at + w0.length, v)], `priority ${w0} → ${v}`, /^[A-Z]/.test(w0) && v === w0.toLowerCase()) : null;
  }

  if (d.code === 'MODEL_INITIAL_ON_LEAF') {
    const p0 = (msg.match(/葉状態\s+(\S+)\s+に/) || [])[1];
    const m = maskSrc(src);
    const blk = p0 ? findStateBlock(m, p0) : null;
    if (!blk || blk.close < 0) return null;
    const inner = m.slice(blk.open, blk.close);
    const y = inner.match(/\binitial\s+\w+\s*;/);
    if (!y) return null;
    const at = blk.open + inner.indexOf(y[0]);
    return R([removal(src, at, at + y[0].length)], `葉状態 ${p0} の不要な "${y[0]}" を削除`);
  }

  if (d.code === 'LEX_INVALID_TOKEN') {
    if (ch === '`') {
      const edits = [];
      const re = /^[ \t]*```[^\n]*(\n|$)/gm;
      let x;
      while ((x = re.exec(src))) edits.push(E(x.index, x.index + x[0].length, ''));
      return edits.length ? R(edits, 'Markdown コードフェンスを削除') : null;
    }
    if (/[\u00b5\u03bc]/.test(ch) && /\d$/.test(before) && src[s + 1] === 's') return R([E(s, s + 1, 'u')], `${ch}s → us`);
    if (after.startsWith('&&')) return R([E(s, s + 2, padWord(src, s, s + 2, 'AND'))], '&& → AND');
    if (after.startsWith('||')) return R([E(s, s + 2, padWord(src, s, s + 2, 'OR'))], '|| → OR');
    if (ch === '!' && src[s + 1] !== '=') return R([E(s, s + 1, 'NOT' + (/\s/.test(src[s + 1] || '') ? '' : ' '))], '! → NOT');
    if (ch === "'") {
      const x = after.match(/^'([^'\n]*)'/);
      return x ? R([E(s, s + x[0].length, '"' + x[1].replace(/"/g, '\\"') + '"')], "'text' → \"text\"") : null;
    }
    if (/[“”„‟]/.test(ch)) {
      const li = lineInfo(src, s);
      return R([E(li.start, li.end, li.text.replace(/[“”„‟]/g, '"'))], '全角引用符 → "');
    }
    if (ch === '[') {
      const m = maskSrc(src);
      const cl = m.indexOf(']', s);
      if (cl < 0) return null;
      const g = src.slice(s + 1, cl).trim();
      const open = m.indexOf('{', cl);
      const semi = m.indexOf(';', cl);
      if (open >= 0 && (semi < 0 || open < semi)) return R([E(s, cl + 1, ''), E(open + 1, open + 1, ' guard ' + g + ';')], `[${g}] → { guard ${g}; }`);
      if (semi >= 0) return R([E(s, semi + 1, '{ guard ' + g + '; }')], `[${g}] → { guard ${g}; }`);
      return null;
    }
    if (ch === '#') return R([E(s, s + 1, '//')], '# コメント → //');
    if (ch === '　') return R([E(s, s + 1, ' ')], '全角スペース → 半角スペース');
    if (/[！-～]/.test(ch)) return R([E(s, s + 1, String.fromCharCode(ch.charCodeAt(0) - 0xFEE0))], '全角文字 → 半角 ASCII');
    return null;
  }

  if (d.code === 'NAME_UNDEFINED') {
    const nm = (msg.match(/([A-Za-z_][\w.]*)\s*は(?:宣言|未定義)/) || [])[1];
    if (!nm) return null;
    const D = declaredNames(src);
    const at = src.indexOf(nm, s) >= s && src.indexOf(nm, s) <= e + nm.length ? src.indexOf(nm, s) : s;
    const rng = [at, at + nm.length];
    if (src.slice(rng[0], rng[1]) !== nm) return null;
    const lit = { TRUE: 'true', True: 'true', FALSE: 'false', False: 'false' };
    if (lit[nm]) return R([E(rng[0], rng[1], lit[nm])], `${nm} → ${lit[nm]}`);
    if (/^(null|NULL|nil|None|undefined)$/.test(nm)) {
      const dl = src.slice(0, rng[0]).match(/:\s*([A-Za-z_]\w*)\s*=\s*$/);
      const ty = dl && dl[1];
      const v = ty === 'int' ? '0' : ty === 'real' ? '0.0' : ty === 'bool' ? 'false' : ty === 'string' ? '""' : ty === 'duration' ? '0ms' : ty && D.enums[ty] ? `${ty}.${D.enums[ty][0]}` : null;
      return v ? R([E(rng[0], rng[1], v)], `${nm} → ${v}`, false) : null;
    }
    if (/タイマー/.test(msg)) {
      const tn = nm.split('.').pop();
      let owners = (D.timerOwner[tn] || []).filter(Boolean);
      if (owners.length > 1) {
        const m = maskSrc(src);
        const here = statePathAt(m, rng[0]);
        const tr = m.slice(0, rng[0]).match(/\btransition\s+\w+\s+from\s+([\w.]+)[^;{}]*$/);
        const ctx = here || (tr ? tr[1] : '');
        owners = owners.filter((o) => ctx === o || ctx.startsWith(o + '.'));
        if (owners.length > 1) owners = [owners.sort((a, b) => b.length - a.length)[0]];
      }
      if (owners.length === 1) return R([E(rng[0], rng[1], owners[0] + '.' + tn)], `timer ${nm} → ${owners[0]}.${tn}`);
      return null;
    }
    const enums = Object.entries(D.enums).filter(([, mem]) => mem.includes(nm));
    if (enums.length === 1 && !nm.includes('.') && src[rng[0] - 1] !== '.') {
      return R([E(rng[0], rng[1], `${enums[0][0]}.${nm}`)], `${nm} → ${enums[0][0]}.${nm}`);
    }
    const pool = /イベント/.test(msg) ? D.events : D.all;
    const ci = pool.filter((c) => c.toLowerCase() === nm.toLowerCase() && c !== nm);
    if (ci.length === 1) return R([E(rng[0], rng[1], ci[0])], `${nm} → ${ci[0]} (大文字小文字修正)`);
    if (/イベント/.test(msg) && /^[A-Za-z_]\w*$/.test(nm) && !D.all.includes(nm) && !didYouMean(nm, D.events) && !DPP_RESERVED.has(nm)) {
      const m = maskSrc(src);
      const ev = [...m.matchAll(/^[ \t]*event\s+[^;]*;[^\n]*\n/gm)].pop();
      const ini = m.search(/^[ \t]*initial\s+\w+\s*;/m);
      const mo = m.search(/\bmodel\s+\w+\s*\{/);
      const atDecl = ev ? ev.index + ev[0].length : ini >= 0 ? ini : mo >= 0 ? m.indexOf('{', mo) + 1 : -1;
      if (atDecl < 0) return null;
      const nl = ev || ini >= 0 ? '' : '\n';
      return R([E(atDecl, atDecl, `${nl}  event ${nm};\n`)], `未宣言イベント event ${nm}; を自動宣言`);
    }
    const sug = didYouMean(nm, pool);
    if (sug) return R([E(rng[0], rng[1], sug)], `${nm} → ${sug} (誤字候補)`, false);
    return null;
  }

  if (d.code === 'NAME_DUPLICATE') {
    const nm = (msg.match(/^(\S+) は重複/) || [])[1];
    if (!nm || !/\btransition\b/.test(src.slice(Math.max(0, s - 20), e + 20))) return null;
    const at = src.indexOf(nm, Math.max(0, s - 1));
    if (at < 0 || at > e + 20) return null;
    let k = 2;
    while (new RegExp('\\b' + nm + '_' + k + '\\b').test(src)) k++;
    return R([E(at, at + nm.length, `${nm}_${k}`)], `重複遷移名 ${nm} → ${nm}_${k}`);
  }

  if (d.code === 'PARSE_EXPECTED_TOKEN' || d.code === 'PARSE_UNEXPECTED_TOKEN') {
    if (/^"language"/.test(expected)) {
      const k = src.search(/\blanguage\s+dpp\b/);
      if (k > 0) return R([E(0, k, '')], '"language dpp 1.0;" より前の不要テキストを削除');
      if (k < 0) return R([E(0, 0, 'language dpp 1.0;\n')], '"language dpp 1.0;" を先頭に追加');
      return null;
    }
    if (/言語版/.test(msg) || /言語版/.test(expected)) {
      const x = after.match(/^[\d.]+/);
      return x ? R([E(s, s + x[0].length, '1.0')], '言語バージョン → 1.0') : null;
    }
    if ((foundWord === '+' || foundWord === '-') && /^([+-])(=|\1)/.test(after)) {
      const op = after[0];
      const tgt = before.match(/([A-Za-z_]\w*)\s*$/);
      if (!tgt) return null;
      const st = s - tgt[0].length;
      const inc = after.match(/^([+-])\1\s*;/);
      if (inc) return R([E(st, s + inc[0].length, `${tgt[1]} = ${tgt[1]} ${op} 1;`)], `${tgt[1]}${op}${op} → ${tgt[1]} = ${tgt[1]} ${op} 1`);
      const asg = after.match(/^[+-]=\s*([^;{}]+?)\s*;/);
      if (!asg) return null;
      const ex = /^[\w.]+$/.test(asg[1]) ? asg[1] : `(${asg[1]})`;
      return R([E(st, s + asg[0].length, `${tgt[1]} = ${tgt[1]} ${op} ${ex};`)], `${tgt[1]} ${op}= ... → ${tgt[1]} = ${tgt[1]} ${op} ...`);
    }
    if (/^(and|or|not|xor)$/.test(foundWord || '') && after.startsWith(foundWord)) {
      return R([E(s, s + foundWord.length, foundWord.toUpperCase())], `${foundWord} → ${foundWord.toUpperCase()}`);
    }
    if (foundWord === '=' && /\bguard\b[^;{}]*$/.test(before)) return R([E(s, s + 1, '==')], 'guard 内の = → ==');
    if (foundWord === '>' && /<\s*$/.test(before)) {
      const lt = before.lastIndexOf('<');
      return R([E(lt, s + 1, '!=')], '<> → !=');
    }
    if (/stateメンバー/.test(expected) && foundWord === 'transition') {
      const h = hoistTransitions(src);
      return h ? { src: h.src, moved: h.moved, why: `state 内の ${h.moved.length} 個の transition を model 直下へ移動`, safe: true } : null;
    }
    if (foundWord === ';' && /(モデル宣言|stateメンバー)/.test(expected) && /\}\s*$/.test(before)) {
      return R([E(s, s + 1, '')], '} の直後の不要な ";" を削除');
    }
    if (/^";"/.test(expected) && foundWord === ',') {
      const m = maskSrc(src);
      const en = m.slice(0, s).lastIndexOf('enum');
      const op = en >= 0 ? m.indexOf('{', en) : -1;
      const cl = op >= 0 ? matchBrace(m, op) : -1;
      if (op < 0 || cl < s) return null;
      const inner = src.slice(op + 1, cl).split(/[,;]/).map((t) => t.trim()).filter(Boolean);
      return R([E(op, cl + 1, `{ ${inner.map((t) => t + ';').join(' ')} }`)], 'enum メンバ区切り "," → ";"');
    }
    if (/^";"/.test(expected) && /^(s|ms|us|min)$/.test(foundWord || '') && /\d\s+$/.test(before)) {
      const ws = before.match(/\s+$/)[0];
      return R([E(s - ws.length, s, '')], '数値と単位の間のスペースを削除');
    }
    if (/^";"/.test(expected) && (foundWord === '}' || foundWord === '<eof>' || /\n/.test(src.slice(prevTokenEnd(src, s), s)))) {
      const p = prevTokenEnd(src, s);
      return R([E(p, p, ';')], `末尾の欠落 ";" を補完`);
    }
    if (/^"\{"/.test(expected) && foundWord === ';') return R([E(s, s + 1, ' {}')], '遷移ボディ "{}" を補完');
    if (/^"priority"/.test(expected) && foundWord === '{') return R([E(s, s, 'priority normal ')], '"priority normal" を補完', false);
    if (/priority/.test(expected) && foundWord === 'to' && /\binternal\s*$/.test(before)) {
      const k = before.lastIndexOf('internal');
      return R([E(k, k + 8, 'external')], 'to 付き internal → external', false);
    }
    if (/^"to"/.test(expected) && foundWord === 'priority' && /\bexternal\s*$/.test(before)) {
      const k = before.lastIndexOf('external');
      return R([E(k, k + 8, 'internal')], '遷移先なし external → internal', false);
    }
    if (/^"\}"/.test(expected) && foundWord === 'guard') {
      const m = maskSrc(src);
      const gEnd = m.indexOf(';', s);
      const act = m.slice(0, s).lastIndexOf('action');
      if (gEnd < 0 || act < 0) return null;
      const g = src.slice(s, gEnd + 1);
      return R([E(s, gEnd + 1, ''), E(act, act, g + ' ')], 'guard を action の前へ移動');
    }
    if ((/識別子/.test(expected) || /式/.test(expected)) && foundWord === ')' && /,\s*$/.test(before)) {
      const c = before.lastIndexOf(',');
      return R([E(c, s, '')], '末尾の余分なカンマを削除');
    }
    return null;
  }

  if (d.code === 'PARSE_TRAILING_INPUT') {
    if (/^\s*;\s*$/.test(after)) return R([E(s, src.length, '\n')], 'モデル末尾の不要な ";" を削除');
    if (/^[\s}]*$/.test(after)) return R([E(s, src.length, '\n')], 'モデル末尾の余分な "}" を削除', false);
    return null;
  }

  if ((d.code === 'TYPE_OPERATOR_UNSUPPORTED' && /realとint|intとreal/.test(msg)) || (d.code === 'TYPE_MISMATCH' && /realが必要ですがint/.test(msg))) {
    const seg = src.slice(s, e);
    const x = seg.match(/(?<![\w.])\d+(?![\w.])/);
    if (x) {
      const at = s + x.index;
      return R([E(at + x[0].length, at + x[0].length, '.0')], `${x[0]} → ${x[0]}.0 (real リテラル)`);
    }
    const ids = [...seg.matchAll(/(?<![\w.])([A-Za-z_]\w*)(?![\w(])/g)].filter((y) => declaredType(src, y[1]) === 'int');
    if (ids.length !== 1) return null;
    const at = s + ids[0].index;
    return R([E(at, at + ids[0][1].length, `to_real(${ids[0][1]})`)], `${ids[0][1]} → to_real(${ids[0][1]})`);
  }

  if (d.code === 'MODEL_SOURCE_INVALID' || d.code === 'MODEL_TARGET_INVALID') {
    const nm = (msg.match(/(?:Source|Target)\s*([\w.]+)/) || [])[1];
    if (!nm) return null;
    const D = declaredNames(src);
    const suf = D.states.filter((p) => p.endsWith('.' + nm));
    const seg = src.slice(s, e);
    const x = seg.match(new RegExp('\\b(from|to)\\s+(' + nm.replace(/\./g, '\\.') + ')(?![\\w.])'));
    if (!x) return null;
    const at = s + x.index + x[0].length - nm.length;
    if (suf.length === 1) return R([E(at, at + nm.length, suf[0])], `${nm} → ${suf[0]} (完全状態パス)`);
    const sug = didYouMean(nm, D.states);
    return sug ? R([E(at, at + nm.length, sug)], `${nm} → ${sug} (誤字候補)`, false) : null;
  }

  if (d.code === 'MODEL_INITIAL_MISSING' && /initialが必要/.test(msg)) {
    const p0 = (msg.match(/^(\S+) には/) || [])[1];
    const m = maskSrc(src);
    const blk = p0 ? findStateBlock(m, p0) : null;
    if (!blk) return null;
    const kid = m.slice(blk.open + 1, blk.close).match(/\bstate\s+([A-Za-z_]\w*)/);
    if (!kid) return null;
    return R([E(blk.open + 1, blk.open + 1, ` initial ${kid[1]};`)], `${p0} に "initial ${kid[1]};" を補完`, false);
  }

  return null;
}

function describeChange(a, b, d, f) {
  if (f.moved) {
    const first = f.moved[0];
    const li = lineInfo(a, first.start);
    return { line: li.line, code: d.code, why: f.why, safe: f.safe !== false, before: li.text, after: '(moved to model level)' };
  }
  let p = 0;
  while (p < a.length && p < b.length && a[p] === b[p]) p++;
  let ea = a.length;
  let eb = b.length;
  while (ea > p && eb > p && a[ea - 1] === b[eb - 1]) { ea--; eb--; }
  const la = lineInfo(a, p);
  const za = lineInfo(a, Math.max(p, ea - 1));
  const zb = lineInfo(b, Math.max(p, eb - 1));
  const cut = (t) => (t.length > 400 ? t.slice(0, 400) + ' …' : t);
  return {
    line: la.line,
    code: d.code,
    why: f.why,
    safe: f.safe !== false,
    before: cut(a.slice(la.start, Math.max(za.end, la.end))),
    after: cut(b.slice(la.start, Math.max(zb.end, la.start))),
  };
}

function patchFor(d, src) {
  let f = null;
  try { f = fixFor(d, src); } catch { f = null; }
  if (!f) return null;
  const next = f.src != null ? f.src : applyEdits(src, f.edits);
  if (next === src) return null;
  const c = describeChange(src, next, d, f);
  return { line: c.line, before: c.before, after: c.after, why: c.why, safe: c.safe };
}

function enrichDiagnostic(d, src) {
  const { s, e } = spanOf(d);
  const li = lineInfo(src, s);
  let sf = null;
  try { sf = situationalFix(d, src); } catch { sf = null; }
  const patch = patchFor(d, src);
  return {
    code: d.code,
    severity: d.severity || 'error',
    message: d.message,
    line: li.line,
    column: li.column,
    startOffset: s,
    endOffset: e,
    excerpt: li.text,
    pointer: ' '.repeat(Math.max(0, li.column - 1)) + '^',
    ...(sf && sf.fix ? { fix: sf.fix } : {}),
    ...(sf && sf.didYouMean ? { didYouMean: sf.didYouMean } : {}),
    ...(patch ? { patch } : {}),
  };
}

function diagnoseDpp(source, opts = {}) {
  const src = String(source || '');
  const r = compileDpp(src, opts);
  const diagnostics = (r.diagnostics || []).map((d) => enrichDiagnostic(d, src));
  const out = { ok: !!r.ok, diagnostics };
  if (!r.ok && opts.previewAutoFix !== false) {
    const af = fixDpp(src, { max: 30, all: false });
    out.autoFix = { fixes: af.applied.length, compilesAfter: af.ok, needsDecision: af.needsDecision };
  }
  return out;
}

function fixDpp(source, opts = {}) {
  const all = !!(opts && opts.all);
  const max = (opts && opts.max) || 80;
  const orig = String(source || '');
  let src = orig;
  const applied = [];
  const tried = new Set();
  let stop = null;

  const firstSig = (r) => {
    const d = (r.diagnostics || []).find((x) => (x.severity || 'error') === 'error');
    return d ? d.code + '|' + spanOf(d).s + '|' + (d.message || '') : '';
  };

  for (let i = 0; i < max; i++) {
    const r = compileDpp(src, opts);
    if (r.ok) break;
    let done = false;
    for (const d of (r.diagnostics || []).filter((x) => (x.severity || 'error') === 'error')) {
      const key = d.code + '|' + spanOf(d).s + '|' + (d.message || '');
      if (tried.has(key)) continue;
      let f = null;
      try { f = fixFor(d, src); } catch { f = null; }
      if (!f) continue;
      if (!f.safe && !all) { stop = stop || d.code; continue; }
      const next = f.src != null ? f.src : applyEdits(src, f.edits);
      tried.add(key);
      if (next === src) continue;
      const rn = compileDpp(next, opts);
      if (!rn.ok && firstSig(rn) === firstSig(r) && (r.diagnostics || []).length <= (rn.diagnostics || []).length) continue;
      applied.push(describeChange(src, next, d, f));
      src = next;
      tried.clear();
      done = true;
      break;
    }
    if (!done) break;
  }

  const finalRes = compileDpp(src, opts);
  const remaining = (finalRes.diagnostics || []).map((d) => enrichDiagnostic(d, src));
  return {
    ok: !!finalRes.ok,
    changed: src !== orig,
    source: src,
    applied,
    remaining,
    needsDecision: !finalRes.ok && !!stop,
  };
}

function suggestCliFlag(word, knownFlags) {
  return didYouMean(word, knownFlags);
}

module.exports = {
  editDistance,
  didYouMean,
  diagnoseDpp,
  fixDpp,
  situationalFix,
  patchFor,
  suggestCliFlag,
};
