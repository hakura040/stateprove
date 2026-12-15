'use strict';
// Builds packages/playground/index.html — a single self-contained HTML browser playground
// bundling @stateprove/smt, @stateprove/core, @stateprove/dpp, and SML's orthogonal diagram engine.
const fs = require('node:fs');
const path = require('node:path');

const ROOT = path.resolve(__dirname, '..');

function collectPackageModules(pkgName, srcDir) {
  const out = {};
  for (const f of fs.readdirSync(srcDir)) {
    if (!f.endsWith('.cjs') && !f.endsWith('.js')) continue;
    const key = `${pkgName}/src/${f}`;
    out[key] = fs.readFileSync(path.join(srcDir, f), 'utf8');
  }
  return out;
}

function checkBrowserPurity(modules) {
  const violations = [];
  for (const [key, src] of Object.entries(modules)) {
    if (!key.startsWith('@stateprove/smt/') && !key.startsWith('@stateprove/core/')) continue;
    if (/require\(['"]node:fs['"]\)/.test(src)) violations.push(`${key}: direct require('node:fs')`);
    if (/require\(['"]node:child_process['"]\)/.test(src)) violations.push(`${key}: direct require('node:child_process')`);
    if (/require\(['"]fs['"]\)/.test(src)) violations.push(`${key}: direct require('fs')`);
    if (/require\(['"]child_process['"]\)/.test(src)) violations.push(`${key}: direct require('child_process')`);
  }
  if (violations.length) {
    throw new Error('Browser purity check failed:\n' + violations.join('\n'));
  }
}

function buildBundleSource() {
  const modules = {
    acorn: '/*\n' + fs.readFileSync(path.join(path.dirname(require.resolve('acorn/package.json')), 'LICENSE'), 'utf8')
      + '\n*/\n' + fs.readFileSync(require.resolve('acorn'), 'utf8'),
    ...collectPackageModules('@stateprove/smt', path.join(ROOT, 'packages/smt/src')),
    ...collectPackageModules('@stateprove/core', path.join(ROOT, 'packages/core/src')),
    ...collectPackageModules('@stateprove/dpp', path.join(ROOT, 'packages/dpp/src')),
    ...collectPackageModules('@stateprove/xstate', path.join(ROOT, 'packages/xstate/src')),
    '@stateprove/playground/diagram-geometry.cjs': fs.readFileSync(path.join(ROOT, 'packages/playground/diagram-geometry.cjs'), 'utf8'),
    '@stateprove/playground/diagram-scene.cjs': fs.readFileSync(path.join(ROOT, 'packages/playground/diagram-scene.cjs'), 'utf8'),
  };
  checkBrowserPurity(modules);

  const aliases = {
    '@stateprove/smt': '@stateprove/smt/src/smt.cjs',
    '@stateprove/smt/smt': '@stateprove/smt/src/smt.cjs',
    '@stateprove/smt/check-unsat': '@stateprove/smt/src/check-unsat.cjs',
    '@stateprove/smt/rational': '@stateprove/smt/src/rational.cjs',
    '@stateprove/smt/simplex': '@stateprove/smt/src/simplex.cjs',
    '@stateprove/smt/bitvec': '@stateprove/smt/src/bitvec.cjs',
    '@stateprove/core': '@stateprove/core/src/index.cjs',
    '@stateprove/core/ir-stepper': '@stateprove/core/src/ir-stepper.cjs',
    '@stateprove/dpp': '@stateprove/dpp/src/index.cjs',
    '@stateprove/xstate': '@stateprove/xstate/src/index.cjs',
    '@stateprove/diagram-geometry': '@stateprove/playground/diagram-geometry.cjs',
    '@stateprove/diagram-scene': '@stateprove/playground/diagram-scene.cjs',
  };

  const entries = Object.entries(modules)
    .map(([k, code]) => `${JSON.stringify(k)}: function(module, exports, require) {\n${code}\n}`)
    .join(',\n');

  return `(function(root) {
  const __modules = {\n${entries}\n};
  const __aliases = ${JSON.stringify(aliases)};
  const __cache = {};
  function __resolve(fromKey, req) {
    if (__aliases[req]) return __aliases[req];
    if (__modules[req]) return req;
    if (req.startsWith('./')) {
      const base = fromKey.slice(0, fromKey.lastIndexOf('/') + 1);
      const cand = base + req.slice(2);
      if (__modules[cand]) return cand;
    }
    throw new Error('Module not found in browser bundle: ' + req + ' (from ' + fromKey + ')');
  }
  function __require(fromKey, req) {
    const key = __resolve(fromKey, req);
    if (__cache[key]) return __cache[key].exports;
    const mod = { exports: {} };
    __cache[key] = mod;
    __modules[key](mod, mod.exports, (r) => __require(key, r));
    return mod.exports;
  }
  root.Stateprove = {
    smt: __require('', '@stateprove/smt'),
    core: __require('', '@stateprove/core'),
    createPortfolioController: __require('', '@stateprove/core/src/worker-portfolio.cjs').createPortfolioController,
    dpp: __require('', '@stateprove/dpp'),
    xstate: __require('', '@stateprove/xstate'),
    diagramGeometry: __require('', '@stateprove/diagram-geometry'),
    diagramScene: __require('', '@stateprove/diagram-scene'),
  };
})(typeof self !== 'undefined' ? self : globalThis);`;
}

function buildHtml(bundleJs) {
  const safeBundle = bundleJs.replace(/<\/script>/gi, '<\\/script>');
  const practicalSamples = {
    'payment-checkout.dpp': fs.readFileSync(path.join(ROOT, 'examples/payment-checkout.dpp'), 'utf8'),
    'ai-agent-approval.dpp': fs.readFileSync(path.join(ROOT, 'examples/ai-agent-approval.dpp'), 'utf8'),
    'retry-api-client.dpp': fs.readFileSync(path.join(ROOT, 'examples/retry-api-client.dpp'), 'utf8'),
  };
  const practicalJson = JSON.stringify(practicalSamples).replace(/<\/script>/gi, '<\\/script>');
  return `<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>Stateprove Playground — 純 JS 形式検証エンジン</title>
<meta name="description" content="Zero-dependency pure JavaScript formal verification engine for .dpp 1.0, XState v5/v6, and Mermaid state machines — IC3ia, 53-bit overflow check, counterexample replay, and Lean 4 certificates directly in your browser." />
<meta property="og:type" content="website" />
<meta property="og:title" content="Stateprove Playground — Pure-JS Formal Verification Engine" />
<meta property="og:description" content="Verify .dpp, XState v5/v6, and Mermaid state machines in your browser with zero dependencies, zero false positives, and Lean 4 proof certificates." />
<meta name="twitter:card" content="summary" />
<link rel="icon" type="image/svg+xml" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Crect width='64' height='64' rx='14' fill='%230284c7'/%3E%3Cpath d='M18 33l9 9 19-21' fill='none' stroke='%23ffffff' stroke-width='7' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E" />
<style>
  :root {
    --bg: #f8fafc;
    --surface: #ffffff;
    --surface-2: #f1f5f9;
    --border: #e2e8f0;
    --border-strong: #cbd5e1;
    --text: #0f172a;
    --text-2: #475569;
    --muted: #64748b;
    --brand: #0284c7;
    --brand-hover: #0369a1;
    --brand-soft: #e0f2fe;
    --ok: #15803d;
    --ok-bg: #dcfce7;
    --ok-border: #86efac;
    --fail: #b91c1c;
    --fail-bg: #fee2e2;
    --fail-border: #fca5a5;
    --warn: #b45309;
    --warn-bg: #fef3c7;
    --warn-border: #fcd34d;
    --shadow-sm: 0 1px 2px rgba(15, 23, 42, 0.06);
    --shadow-md: 0 4px 12px rgba(15, 23, 42, 0.08);
  }
  [data-theme="dark"] {
    --bg: #0b1120;
    --surface: #111827;
    --surface-2: #1e293b;
    --border: #334155;
    --border-strong: #475569;
    --text: #f1f5f9;
    --text-2: #cbd5e1;
    --muted: #94a3b8;
    --brand: #38bdf8;
    --brand-hover: #0ea5e9;
    --brand-soft: #0c4a6e;
    --ok: #4ade80;
    --ok-bg: #052e16;
    --ok-border: #166534;
    --fail: #f87171;
    --fail-bg: #450a0a;
    --fail-border: #991b1b;
    --warn: #fbbf24;
    --warn-bg: #451a03;
    --warn-border: #92400e;
    --shadow-sm: 0 1px 2px rgba(0, 0, 0, 0.3);
    --shadow-md: 0 4px 14px rgba(0, 0, 0, 0.45);
  }
  [data-theme="dark"] pre.highlight-layer { color: #e2e8f0; }
  [data-theme="dark"] textarea.code-editor { caret-color: #f8fafc; }
  [data-theme="dark"] .hl-kw { color: #38bdf8; }
  [data-theme="dark"] .hl-ty { color: #c084fc; }
  [data-theme="dark"] .hl-op { color: #fbbf24; }
  [data-theme="dark"] .hl-num { color: #2dd4bf; }
  [data-theme="dark"] .hl-str { color: #4ade80; }
  [data-theme="dark"] .diagram-viewport { background-color: #0f172a; background-image: radial-gradient(#334155 1px, transparent 1px); }
  [data-theme="dark"] .inspector-card { background: rgba(17, 24, 39, 0.95); }
  [data-theme="dark"] .verdict-banner.PROVED, [data-theme="dark"] .verdict-banner.PROVED_EXACT_REALS { color: #bbf7d0; }
  [data-theme="dark"] .verdict-banner.FAILS { color: #fecaca; }
  [data-theme="dark"] .verdict-banner.UNKNOWN, [data-theme="dark"] .verdict-banner.RUNNING { color: #fde68a; }
  body.embed-mode header, body.embed-mode .editor-col, body.embed-mode .resizer, body.embed-mode #toggleEditorBtn { display: none !important; }
  .embed-badge {
    position: fixed;
    right: 12px;
    bottom: 52px;
    z-index: 30;
    display: none;
    background: var(--surface);
    border: 1px solid var(--border-strong);
    color: var(--brand);
    padding: 5px 10px;
    border-radius: 999px;
    font-size: 11.5px;
    font-weight: 700;
    text-decoration: none;
    box-shadow: var(--shadow-md);
  }
  body.embed-mode .embed-badge { display: inline-flex; align-items: center; gap: 4px; }
  * { box-sizing: border-box; }
  html, body { height: 100%; margin: 0; overflow: hidden; }
  body {
    font-family: system-ui, -apple-system, "Segoe UI", "Hiragino Sans", "Meiryo", sans-serif;
    background: var(--bg);
    color: var(--text);
    display: flex;
    flex-direction: column;
  }

  header {
    height: 54px;
    flex-shrink: 0;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    padding: 0 16px;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    box-shadow: var(--shadow-sm);
    z-index: 20;
  }
  .header-left {
    display: flex;
    align-items: center;
    gap: 10px;
    min-width: 0;
    flex: 1;
  }
  .header-right {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-shrink: 0;
  }
  .brand {
    display: flex;
    align-items: center;
    gap: 8px;
    font-weight: 700;
    font-size: 15px;
    color: var(--text);
    white-space: nowrap;
    flex-shrink: 0;
  }
  .brand-sub {
    font-size: 11px;
    font-weight: 500;
    color: var(--muted);
    background: var(--surface-2);
    border: 1px solid var(--border);
    padding: 2px 7px;
    border-radius: 999px;
  }
  .sample-select {
    background: var(--surface);
    color: var(--text);
    border: 1px solid var(--border-strong);
    border-radius: 8px;
    padding: 0 10px;
    height: 34px;
    line-height: 32px;
    font-size: 13px;
    font-weight: 500;
    flex: 0 1 380px;
    width: 380px;
    max-width: 100%;
    min-width: 160px;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    cursor: pointer;
    box-sizing: border-box;
  }
  .sample-select:focus { outline: 2px solid var(--brand-soft); border-color: var(--brand); }

  .btn {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    border-radius: 8px;
    padding: 6px 12px;
    font-size: 12.5px;
    font-weight: 600;
    cursor: pointer;
    border: 1px solid var(--border-strong);
    background: var(--surface);
    color: var(--text);
    transition: background 0.12s, border-color 0.12s, transform 0.05s;
    white-space: nowrap;
  }
  .btn:hover:not(:disabled) { background: var(--surface-2); }
  .btn:active:not(:disabled) { transform: translateY(1px); }
  .btn:disabled { opacity: 0.5; cursor: not-allowed; }
  .btn-primary {
    background: var(--brand);
    border-color: var(--brand);
    color: #ffffff;
    box-shadow: 0 1px 2px rgba(2, 132, 199, 0.25);
  }
  .btn-primary:hover:not(:disabled) { background: var(--brand-hover); border-color: var(--brand-hover); }
  .btn-ok { background: var(--ok-bg); border-color: var(--ok-border); color: var(--ok); }
  .btn-ok:hover:not(:disabled) { background: #bbf7d0; }
  .btn-danger { background: var(--fail-bg); border-color: var(--fail-border); color: var(--fail); }
  .btn-sm { padding: 3px 9px; font-size: 12px; border-radius: 6px; }

  .workspace {
    flex: 1;
    display: flex;
    min-height: 0;
    min-width: 0;
    overflow: hidden;
  }
  .editor-col {
    width: 36%;
    min-width: 280px;
    max-width: 65%;
    display: flex;
    flex-direction: column;
    background: var(--surface);
    border-right: 1px solid var(--border);
    min-height: 0;
  }
  .resizer {
    width: 5px;
    cursor: col-resize;
    background: transparent;
    transition: background 0.15s;
    flex-shrink: 0;
  }
  .resizer:hover, .resizer.dragging { background: var(--brand); }
  .stage-col {
    flex: 1;
    min-width: 0;
    min-height: 0;
    display: flex;
    flex-direction: column;
    background: var(--bg);
    overflow: hidden;
  }

  .panel-bar {
    height: 40px;
    flex-shrink: 0;
    padding: 0 10px 0 12px;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    font-size: 12px;
  }
  .panel-title { font-weight: 700; color: var(--text-2); display: flex; align-items: center; gap: 6px; }
  .pill {
    display: inline-flex;
    align-items: center;
    gap: 5px;
    padding: 2px 9px;
    border-radius: 999px;
    font-size: 11.5px;
    font-weight: 600;
  }
  .pill-ok { background: var(--ok-bg); color: var(--ok); }
  .pill-fail { background: var(--fail-bg); color: var(--fail); }
  .pill-warn { background: var(--warn-bg); color: var(--warn); }
  .pill-neutral { background: var(--surface-2); color: var(--text-2); border: 1px solid var(--border); }

  .editor-wrap {
    flex: 1;
    display: flex;
    min-height: 0;
    overflow: hidden;
    background: #fcfdff;
  }
  .gutter {
    width: 44px;
    padding: 12px 8px 12px 4px;
    text-align: right;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 12.5px;
    line-height: 1.55;
    color: #94a3b8;
    background: var(--surface-2);
    border-right: 1px solid var(--border);
    user-select: none;
    overflow: hidden;
    white-space: pre;
    flex-shrink: 0;
  }
  .editor-stack {
    flex: 1;
    min-width: 0;
    position: relative;
    overflow: hidden;
  }
  pre.highlight-layer, textarea.code-editor {
    position: absolute;
    inset: 0;
    width: 100%;
    height: 100%;
    margin: 0;
    border: none;
    outline: none;
    padding: 12px;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 12.5px;
    line-height: 1.55;
    white-space: pre;
    overflow: auto;
    tab-size: 2;
    box-sizing: border-box;
  }
  pre.highlight-layer {
    pointer-events: none;
    color: #0f172a;
    background: transparent;
    overflow: hidden;
    z-index: 1;
  }
  textarea.code-editor {
    resize: none;
    color: transparent;
    caret-color: #0f172a;
    background: transparent;
    z-index: 2;
  }
  .hl-kw { color: #0369a1; font-weight: 600; }
  .hl-ty { color: #7c3aed; font-weight: 600; }
  .hl-op { color: #b45309; font-weight: 700; }
  .hl-num { color: #0f766e; }
  .hl-str { color: #15803d; }
  .hl-cmt { color: #94a3b8; font-style: italic; }

  .dropdown { position: relative; display: inline-flex; }
  .dropdown-menu {
    position: absolute;
    top: calc(100% + 6px);
    right: 0;
    min-width: 240px;
    background: var(--surface);
    border: 1px solid var(--border-strong);
    border-radius: 10px;
    box-shadow: var(--shadow-md);
    padding: 4px;
    display: none;
    flex-direction: column;
    gap: 2px;
    z-index: 40;
  }
  .dropdown-menu.open { display: flex; }
  .dropdown-item {
    border: none;
    background: transparent;
    text-align: left;
    padding: 7px 10px;
    border-radius: 7px;
    font-size: 12.5px;
    color: var(--text);
    cursor: pointer;
    display: flex;
    align-items: center;
    gap: 8px;
  }
  .dropdown-item:hover { background: var(--surface-2); }
  .dropdown-sep { height: 1px; background: var(--border); margin: 4px 6px; }
  .model-stats {
    height: 32px;
    flex-shrink: 0;
    padding: 0 12px;
    background: var(--surface-2);
    border-top: 1px solid var(--border);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    font-size: 11.5px;
    color: var(--muted);
    white-space: nowrap;
    overflow: hidden;
  }
  .model-stats b { color: var(--text-2); }

  .stage-bar {
    height: 40px;
    flex-shrink: 0;
    padding: 0 12px;
    background: var(--surface);
    border-bottom: 1px solid var(--border);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
  }
  .tabs {
    display: inline-flex;
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 2px;
    gap: 2px;
  }
  .tab-btn {
    border: none;
    background: transparent;
    color: var(--text-2);
    font-size: 12px;
    font-weight: 600;
    padding: 4px 10px;
    border-radius: 6px;
    cursor: pointer;
    display: inline-flex;
    align-items: center;
    gap: 5px;
    white-space: nowrap;
  }
  .tab-btn.active {
    background: var(--surface);
    color: var(--brand);
    box-shadow: var(--shadow-sm);
  }
  .breadcrumbs {
    display: flex;
    align-items: center;
    gap: 4px;
    overflow-x: auto;
    white-space: nowrap;
  }
  .crumb {
    border: 1px solid var(--border);
    background: var(--surface);
    color: var(--brand);
    border-radius: 6px;
    padding: 2px 8px;
    font-size: 12px;
    font-weight: 600;
    cursor: pointer;
  }
  .crumb.current {
    background: var(--brand-soft);
    border-color: #7dd3fc;
    color: #0369a1;
    cursor: default;
  }

  .tab-panel {
    flex: 1;
    min-height: 0;
    min-width: 0;
    display: none;
    flex-direction: column;
    position: relative;
    overflow: hidden;
  }
  .tab-panel.active { display: flex; }

  /* SML-style Interactive Pan/Zoom Canvas */
  .diagram-viewport {
    flex: 1;
    min-height: 0;
    position: relative;
    overflow: hidden;
    background-color: #f8fafc;
    background-image: radial-gradient(#cbd5e1 1px, transparent 1px);
    background-size: 20px 20px;
    cursor: grab;
  }
  .diagram-viewport.panning { cursor: grabbing; }
  .diagram-canvas {
    position: absolute;
    left: 0;
    top: 0;
    transform-origin: 0 0;
    will-change: transform;
  }
  .diagram-canvas svg { display: block; user-select: none; }

  /* SML-style Inspector Popover Card on Diagram */
  .inspector-card {
    position: absolute;
    left: 14px;
    top: 14px;
    max-width: 340px;
    background: rgba(255, 255, 255, 0.96);
    backdrop-filter: blur(8px);
    border: 1px solid var(--border-strong);
    border-radius: 10px;
    padding: 10px 12px;
    box-shadow: var(--shadow-md);
    font-size: 12px;
    z-index: 12;
    display: none;
  }
  .inspector-card.open { display: block; }
  .inspector-head {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    margin-bottom: 6px;
    font-weight: 700;
    color: var(--text);
  }
  .inspector-row { margin-top: 5px; color: var(--text-2); line-height: 1.45; }
  .inspector-code {
    display: block;
    margin-top: 2px;
    padding: 4px 7px;
    background: var(--surface-2);
    border-radius: 5px;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    font-size: 11.5px;
    color: var(--text);
    white-space: pre-wrap;
    word-break: break-all;
  }

  .floating-controls {
    position: absolute;
    right: 14px;
    bottom: 14px;
    display: flex;
    align-items: center;
    gap: 4px;
    background: rgba(255, 255, 255, 0.94);
    backdrop-filter: blur(6px);
    border: 1px solid var(--border-strong);
    border-radius: 10px;
    padding: 4px 6px;
    box-shadow: var(--shadow-md);
    z-index: 10;
  }
  .floating-controls select {
    border: none;
    background: transparent;
    color: var(--text-2);
    font-size: 12px;
    font-weight: 600;
    padding: 3px 6px;
    cursor: pointer;
  }
  .floating-controls .divider { width: 1px; height: 18px; background: var(--border); margin: 0 2px; }
  .icon-btn {
    border: none;
    background: transparent;
    color: var(--text-2);
    font-size: 12px;
    font-weight: 700;
    padding: 4px 8px;
    border-radius: 6px;
    cursor: pointer;
  }
  .icon-btn:hover { background: var(--surface-2); color: var(--text); }
  .zoom-pct { font-size: 11.5px; font-weight: 600; color: var(--muted); min-width: 38px; text-align: center; }

  .dock-bar {
    flex-shrink: 0;
    background: var(--surface);
    border-top: 1px solid var(--border);
    padding: 9px 14px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    box-shadow: 0 -2px 8px rgba(15, 23, 42, 0.04);
  }
  .dock-left { display: flex; align-items: center; gap: 10px; flex-wrap: wrap; min-width: 0; }
  .dock-msg { font-size: 12.5px; color: var(--text-2); }
  .replay-controls { display: flex; align-items: center; gap: 6px; }

  /* Simulator & Verify Scrollable Areas */
  .scroll-panel {
    flex: 1;
    overflow: auto;
    padding: 14px 16px;
    display: flex;
    flex-direction: column;
    gap: 12px;
  }
  .card {
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 13px 15px;
    box-shadow: var(--shadow-sm);
  }
  .card-title { margin: 0 0 9px; font-size: 13px; font-weight: 700; color: var(--text); display: flex; align-items: center; justify-content: space-between; gap: 8px; }
  .sim-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
  .ev-list { display: flex; flex-wrap: wrap; gap: 6px; }
  .ev-btn {
    border: 1px solid var(--border-strong);
    background: var(--surface);
    color: var(--text);
    border-radius: 7px;
    padding: 5px 10px;
    font-size: 12px;
    font-weight: 600;
    font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    cursor: pointer;
  }
  .ev-btn:hover { background: var(--brand-soft); border-color: var(--brand); color: var(--brand-hover); }
  .input-row { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 5px 0; border-bottom: 1px solid var(--border); font-size: 12.5px; }
  .input-row:last-child { border-bottom: none; }
  .input-row input[type="number"], .input-row input[type="text"] {
    width: 110px; padding: 3px 6px; border: 1px solid var(--border-strong); border-radius: 5px; font-family: monospace; font-size: 12px;
  }
  .verdict-banner {
    display: flex;
    align-items: flex-start;
    gap: 12px;
    padding: 14px 16px;
    border-radius: 10px;
    border: 1px solid var(--border);
  }
  .verdict-banner.PROVED, .verdict-banner.PROVED_EXACT_REALS { background: var(--ok-bg); border-color: var(--ok-border); color: #14532d; }
  .verdict-banner.FAILS { background: var(--fail-bg); border-color: var(--fail-border); color: #7f1d1d; }
  .verdict-banner.UNKNOWN, .verdict-banner.RUNNING { background: var(--warn-bg); border-color: var(--warn-border); color: #78350f; }
  .verdict-icon { font-size: 22px; line-height: 1; }
  .verdict-title { font-size: 15px; font-weight: 700; margin-bottom: 3px; }
  .verdict-sub { font-size: 12.5px; opacity: 0.9; }

  .timeline { display: flex; flex-direction: column; gap: 6px; }
  .step-row {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    padding: 7px 10px;
    border: 1px solid var(--border);
    border-radius: 8px;
    cursor: pointer;
    background: var(--surface);
    font-size: 12px;
  }
  .step-row:hover { background: var(--surface-2); }
  .step-row.active { border-color: var(--brand); background: var(--brand-soft); }
  .step-mono { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-weight: 600; }

  table.vars-table { width: 100%; border-collapse: collapse; font-size: 12px; }
  table.vars-table th, table.vars-table td { text-align: left; padding: 5px 8px; border-bottom: 1px solid var(--border); font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }
  table.vars-table th { color: var(--muted); font-family: inherit; font-weight: 600; background: var(--surface-2); }

  pre.code-block {
    margin: 0;
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 10px 12px;
    font-size: 12px;
    overflow: auto;
    color: var(--text);
  }

  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: rgba(15, 23, 42, 0.45);
    display: none;
    place-items: center;
    z-index: 50;
  }
  .modal-backdrop.open { display: grid; }
  .modal {
    background: var(--surface);
    border-radius: 12px;
    max-width: 640px;
    width: 92%;
    max-height: 86vh;
    padding: 18px 20px;
    box-shadow: 0 16px 40px rgba(15, 23, 42, 0.22);
    display: flex;
    flex-direction: column;
  }
  .modal p, .modal li { font-size: 13px; line-height: 1.6; color: var(--text-2); }
  .modal ul { padding-left: 18px; margin: 8px 0 12px; }

  .editor-col.collapsed { display: none; }
  .resizer.collapsed { display: none; }
  .drop-overlay {
    position: fixed;
    inset: 0;
    background: rgba(14, 165, 233, 0.14);
    border: 3px dashed var(--brand);
    display: none;
    align-items: center;
    justify-content: center;
    z-index: 80;
    pointer-events: none;
  }
  .drop-overlay.active { display: flex; }
  .drop-overlay-box {
    background: rgba(255, 255, 255, 0.96);
    border: 1px solid var(--brand);
    border-radius: 14px;
    padding: 20px 28px;
    font-size: 15px;
    font-weight: 700;
    color: var(--brand);
    box-shadow: var(--shadow-md);
  }
  button:focus-visible, textarea:focus-visible { outline: 3px solid #5288ef; outline-offset: -3px; }
  .dock-msg, .verdict-sub { overflow-wrap: anywhere; }
  @media (max-width: 1190px) {
    header { height:auto; flex-wrap:wrap; padding:6px 10px; gap:6px; }
    .header-left { flex: 0 0 auto; }
    .header-right { max-width:100%; flex-shrink:1; }
    .header-right, .replay-controls { flex-wrap:wrap; gap:4px; }
    .header-right .btn { padding:0 7px; }
    .brand-sub { display:none; }
  }
  @media (max-width: 860px) {
    .workspace { flex-direction: column; }
    .editor-col { width: 100% !important; max-width: none; height: 38%; border-right: none; border-bottom: 1px solid var(--border); }
    .resizer { display: none; }
    .brand-sub { display: none; }
    .sim-grid { grid-template-columns: 1fr; }
  }
</style>
</head>
<body>
<header>
  <div class="header-left">
    <div class="brand">
      <span>Stateprove</span>
      <span class="brand-sub">純 JS 形式検証</span>
    </div>
    <select id="language" class="btn" aria-label="Language / 言語" style="padding:0 6px;">
      <option value="en">English</option><option value="ja">日本語</option>
    </select>
    <button id="samplesBtn" class="btn" title="サンプルモデルを開く">📚 サンプル</button>
  </div>
  <div class="header-right">
    <button id="proveBtn" class="btn btn-primary" title="Ctrl+Enter でも実行可能">▶ 形式検証を実行</button>
    <button id="stopBtn" class="btn btn-danger" style="display:none;">■ 中止</button>
    <div class="dropdown">
      <button id="exportBtn" class="btn" title="図・コード・検証レポートを出力">📤 出力 ▾</button>
      <div id="exportMenu" class="dropdown-menu">
        <button class="dropdown-item" data-export="copy-png">📋 画像（PNG）をクリップボードにコピー</button>
        <button class="dropdown-item" data-export="svg">🖼️ SVG 画像をダウンロード</button>
        <button class="dropdown-item" data-export="png">📷 PNG 画像をダウンロード</button>
        <div class="dropdown-sep"></div>
        <button class="dropdown-item" data-export="dpp">💾 .dpp ファイルを保存</button>
        <button class="dropdown-item" data-export="mermaid">📊 Mermaid コードをコピー</button>
        <button class="dropdown-item" data-export="xstate">⚡ XState v5 コードをコピー</button>
        <div class="dropdown-sep"></div>
        <button class="dropdown-item" data-export="pr-md">📝 GitHub PR 用検証レポートをコピー</button>
        <button class="dropdown-item" data-export="embed-iframe">🧩 閲覧専用埋め込み (&lt;iframe&gt;) をコピー</button>
      </div>
    </div>
    <button id="historyBtn" class="btn" title="編集履歴から復元">🕒 履歴</button>
    <button id="shareBtn" class="btn">🔗 URL 共有</button>
    <button id="themeBtn" aria-label="ライト・ダーク切替" class="btn" title="ライト / ダーク切替" style="padding:0 9px;">🌙</button>
    <button id="helpBtn" class="btn" title="使い方と .dpp 文法">？ ガイド</button>
  </div>
</header>

<div class="workspace">
  <section class="editor-col" id="editorCol">
    <div class="panel-bar">
      <span class="panel-title">仕様エディタ <span style="font-weight:400;font-size:11px;color:var(--muted);">(.dpp / Mermaid / XState 貼付可)</span></span>
      <div style="display:flex;align-items:center;gap:6px;">
        <select id="snippetSelect" class="btn" style="height:24px;padding:0 6px;font-size:11.5px;" title="カーソル位置へ .dpp 雛形を挿入">
          <option value="">＋ 雛形</option>
          <option value="state">state ブロック</option>
          <option value="transition">transition 定義</option>
          <option value="invariant">invariant 条件</option>
          <option value="timer">timer + timeout</option>
          <option value="enum">enum 列挙型</option>
        </select>
        <button id="importBtn" class="btn" style="height:24px;padding:0 8px;font-size:11.5px;" title="Mermaid や XState から変換">📥 取込</button>
        <span id="compileStatus" class="pill pill-ok">構文 OK</span>
      </div>
    </div>
    <div class="editor-wrap">
      <div id="gutter" class="gutter">1</div>
      <div class="editor-stack">
        <pre id="highlightLayer" class="highlight-layer" aria-hidden="true"></pre>
        <textarea aria-label="状態機械の仕様" id="editor" class="code-editor" spellcheck="false" placeholder="// .dpp 1.0 を記述するか、Mermaid (stateDiagram-v2) / XState をそのまま貼り付けてください..."></textarea>
      </div>
    </div>
    <div class="model-stats">
      <div id="modelStats" style="display:flex;gap:12px;"></div>
      <span style="font-size:11px;color:#94a3b8;">Ctrl+Enter: 検証 / ドラッグ: 図移動 / ホイール: 拡大縮小</span>
    </div>
  </section>

  <div class="resizer" id="resizer" title="ドラッグして幅を調整"></div>

  <section class="stage-col">
    <div class="stage-bar">
      <div style="display:flex;align-items:center;gap:8px;min-width:0;">
        <button id="toggleEditorBtn" class="btn" style="height:26px;padding:0 8px;font-size:11.5px;" title="エディタを折りたたんで図と検証結果を広く表示">◧ ワイド表示</button>
        <div class="breadcrumbs" id="breadcrumbs"></div>
      </div>
      <div class="tabs" role="tablist">
        <button class="tab-btn active" data-tab="diagram" id="tabDiagramBtn">🗺️ 状態遷移図</button>
        <button class="tab-btn" data-tab="verify" id="tabVerifyBtn">🔍 検証結果 <span id="tabVerifyBadge"></span></button>
      </div>
    </div>

    <!-- Tab 1: Interactive Pan/Zoom Diagram + Inspector -->
    <div class="tab-panel active" id="panelDiagram">
      <div id="diagramViewport" class="diagram-viewport">
        <div id="diagramCanvas" class="diagram-canvas"></div>
        <div id="inspectorCard" class="inspector-card"></div>
        <div class="floating-controls">
          <select id="routeMode" title="配線スタイル">
            <option value="ortho4" selected>直交ルート</option>
            <option value="bundle">束ねルート</option>
            <option value="curve">曲線</option>
          </select>
          <div class="divider"></div>
          <button id="zoomOutBtn" class="icon-btn" title="縮小">−</button>
          <span id="zoomPct" class="zoom-pct">100%</span>
          <button id="zoomInBtn" class="icon-btn" title="拡大">＋</button>
          <button id="zoomResetBtn" class="icon-btn" title="画面に合わせる">Fit</button>
        </div>
      </div>
      <div class="dock-bar" id="dockBar">
        <div class="dock-left" id="dockLeft" role="status" aria-live="polite" aria-atomic="true">
          <span class="pill pill-neutral">待機中</span>
          <span class="dock-msg">図を <b>ドラッグで移動</b>・<b>ホイールで拡大縮小</b>・<b>クリックで詳細確認＆コード移動</b> できます。</span>
        </div>
        <div class="replay-controls" id="dockReplay" style="display:none;">
          <button id="stepPrevBtn" class="btn btn-sm" title="左矢印キー (←)">◀ 前の手順</button>
          <span id="stepCounter" aria-live="polite" style="font-size:12px;font-weight:700;color:var(--text-2);min-width:54px;text-align:center;"></span>
          <button id="stepNextBtn" class="btn btn-sm" title="右矢印キー (→)">次の手順 ▶</button>
          <button id="openVerifyBtn" class="btn btn-sm">詳細</button>
        </div>
      </div>
    </div>

    <!-- Tab 2: Verification Report & Counterexample Stepper -->
    <div class="tab-panel" id="panelVerify">
      <div class="scroll-panel" id="verifyContent">
        <div class="card">
          <div class="card-title">形式検証レポート</div>
          <p style="margin:0;font-size:13px;color:var(--text-2);">
            まだ検証が実行されていません。上部の <b>「▶ 形式検証を実行」</b>（または <b>Ctrl+Enter</b>）をクリックしてください。
          </p>
        </div>
      </div>
    </div>
  </section>
</div>

<div id="dropOverlay" class="drop-overlay">
  <div class="drop-overlay-box">📂 ファイルをドロップして読み込み（.dpp / Mermaid / XState / SCXML）</div>
</div>
<a id="embedOpenLink" class="embed-badge" href="#" target="_blank" rel="noopener">Stateprove で開く ↗</a>

<!-- Samples Modal -->
<div class="modal-backdrop" id="samplesModal">
  <div class="modal">
    <div style="display:flex;align-items:center;justify-content:space-between;margin-bottom:8px;">
      <h2 style="margin:0;font-size:16px;">📚 サンプルモデル</h2>
      <button id="clearEditorBtn" class="btn" style="height:26px;font-size:11.5px;">📄 白紙に戻す</button>
    </div>
    <p style="margin:0 0 10px;font-size:12.5px;color:var(--text-2);">試したいモデルを選択すると、読み込みと同時に形式検証が実行されます。</p>
    <div id="samplesList" style="overflow:auto;max-height:58vh;display:flex;flex-direction:column;gap:6px;"></div>
    <div style="text-align:right;margin-top:12px;">
      <button id="closeSamplesBtn" class="btn">閉じる</button>
    </div>
  </div>
</div>

<!-- History Snapshots Modal -->
<div class="modal-backdrop" id="historyModal">
  <div class="modal">
    <div style="display:flex;align-items:center;justify-content:space-between;margin-bottom:8px;">
      <h2 style="margin:0;font-size:16px;">🕒 編集履歴（ローカル自動スナップショット）</h2>
      <div style="display:flex;gap:6px;">
        <button id="saveSnapBtn" class="btn btn-primary" style="height:26px;font-size:11.5px;">＋ 今すぐ保存</button>
        <button id="clearHistBtn" class="btn" style="height:26px;font-size:11.5px;">履歴だけ削除</button>
      </div>
    </div>
    <label><input id="modelStorage" type="checkbox"> この端末に下書きと検証履歴を保存する</label>
    <p style="font-size:12px">保存は初期設定でオフです。オフにしても保存済みのデータは残ります。</p>
    <button class="btn" id="eraseModels">下書き・履歴・現在のURLを消去</button>
    <p role="status" id="eraseStatus"></p>
    <div id="historyList" style="overflow:auto;max-height:55vh;display:flex;flex-direction:column;gap:6px;"></div>
    <div style="text-align:right;margin-top:12px;">
      <button id="closeHistoryBtn" class="btn">閉じる</button>
    </div>
  </div>
</div>

<!-- Quick Guide & .dpp Reference Modal -->
<div class="modal-backdrop" id="helpModal">
  <div class="modal">
    <div style="display:flex;align-items:center;justify-content:space-between;margin-bottom:10px;">
      <h2 style="margin:0;font-size:16px;">ガイド &amp; .dpp 1.0 文法リファレンス</h2>
      <div class="tabs">
        <button class="tab-btn active" id="helpTabUsage">使い方</button>
        <button class="tab-btn" id="helpTabSyntax">.dpp 文法</button>
      </div>
    </div>
    <div id="helpBodyUsage" style="overflow:auto;">
      <p>Stateprove は、サーバーや WASM を使わず <b>ブラウザ単体（純 JavaScript）</b> でステートマシンの安全性を記号証明する形式検証エンジンです。</p>
      <ul>
        <li><b>📥 Mermaid / XState をそのまま貼り付け</b>: <code>stateDiagram-v2</code> や XState v5 の <code>createMachine({ ... })</code> / JSON を左エディタ（または「📥 取込」）に貼ると自動変換＆形式検証できます。</li>
        <li><b>🗺️ 状態遷移図の操作</b>: ドラッグでパン移動、マウスホイールでカーソル中心ズーム、状態／遷移クリックで詳細表示＆該当コード行へジャンプ、複合状態のダブルクリック（または「開く ›」）で階層展開。</li>
        <li><b>✅ 安全証明（PROVED） / ❌ 反例発見（FAILS）</b>: <code>Ctrl+Enter</code> または「▶ 形式検証を実行」で 1+1 並列 Web Worker 検証を実行。反例は <code>←</code> / <code>→</code> キーでもコマ送り再生できます。</li>
        <li><b>📤 持ち帰り＆PR共有</b>: ヘッダーの「📤 出力」から SVG / PNG / Mermaid / XState v5 / GitHub PR 用 Markdown レポートを 1 クリック取得できます。</li>
      </ul>
      <div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:10px;padding-top:10px;border-top:1px solid var(--border);font-size:12.5px;">
        <a href="https://github.com/hakura040/stateprove" target="_blank" rel="noopener" style="color:var(--brand);font-weight:600;text-decoration:none;">📦 GitHub (CLI / VS Code / MCP) ↗</a>
      </div>
    </div>
    <div id="helpBodySyntax" style="display:none;overflow:auto;">
      <pre class="code-block" style="font-size:11.5px;line-height:1.5;">language dpp 1.0;
model Name {
  enum Mode { Manual; Auto; }            // メンバーは ; 区切り
  input ready: bool = false;             // 外部入力（代入不可）
  var   count: int = 0;                  // 状態変数（action/entry/exit で代入可）
  const Limit: duration = 500ms;         // 定数（duration: us/ms/s/min）
  event START(speed: real);              // 引数付きイベント
  initial Root;                          // 初期状態（トップレベル単純名）

  state Root {
    initial Idle;
    invariant count >= 0 AND count &lt;= 10; // 論理演算子は AND / OR / XOR / NOT
    state Idle {
      timer t;                           // 完全パス: Root.Idle.t
      entry { start Root.Idle.t for Limit; }
      exit  { cancel Root.Idle.t; }
    }
    state Active { }
  }

  // external（状態遷移あり）/ internal（状態変更なし）
  // 優先度: interrupt > high > normal > low
  transition Go from Root.Idle on START external to Root.Active priority normal {
    guard ready AND speed >= 0.0;        // real は 0.0 表記、guard は action より前
    action { count = count + 1; }
  }
  transition Timeout from Root.Idle on timeout(Root.Idle.t) external to Root.Active priority high {}
}</pre>
    </div>
    <div style="text-align:right;margin-top:12px;">
      <button id="closeHelpBtn" class="btn btn-primary">閉じる</button>
    </div>
  </div>
</div>

<!-- Mermaid / XState Import Modal -->
<div class="modal-backdrop" id="importModal">
  <div class="modal">
    <div style="display:flex;align-items:center;justify-content:space-between;margin-bottom:8px;">
      <h2 style="margin:0;font-size:16px;">📥 Mermaid / XState から .dpp へ変換</h2>
      <div style="display:flex;gap:6px;">
        <button id="fillMermaidSample" class="btn" style="height:26px;font-size:11.5px;">Mermaid 例</button>
        <button id="fillXstateSample" class="btn" style="height:26px;font-size:11.5px;">XState 例</button>
      </div>
    </div>
    <p style="margin:0 0 8px;font-size:12.5px;color:var(--text-2);">
      Mermaid（<code>stateDiagram-v2</code>）または XState v5（<code>createMachine({ ... })</code> / JSON）を貼り付けてください。
    </p>
    <textarea id="importInput" style="width:100%;height:220px;font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:12px;padding:10px;border:1px solid var(--border-strong);border-radius:8px;resize:vertical;box-sizing:border-box;" placeholder="stateDiagram-v2&#10;  [*] --> Idle&#10;  Idle --> Running : START&#10;&#10;または createMachine({ id: '...', initial: 'idle', states: { ... } })"></textarea>
    <div id="importError" style="color:var(--fail);font-size:12px;margin-top:6px;min-height:16px;"></div>
    <div style="display:flex;align-items:center;justify-content:space-between;gap:8px;margin-top:8px;flex-wrap:wrap;">
      <label style="font-size:12px;color:var(--text-2);display:inline-flex;align-items:center;gap:6px;cursor:pointer;">
        <input type="checkbox" id="importAbstract" />
        XState の <code>invoke</code> / 副作用を自動抽象化（--abstract）
      </label>
      <div style="display:flex;gap:8px;">
        <button id="closeImportBtn" class="btn">キャンセル</button>
        <button id="runImportBtn" class="btn btn-primary">✨ 変換して形式検証</button>
      </div>
    </div>
  </div>
</div>

<script id="stateprove-bundle">
${safeBundle}
</script>
<script>
(function() {
  const { dpp, xstate, diagramGeometry, diagramScene } = window.Stateprove;
  // every text of a model, a result, a file or an error put into innerHTML goes through escHtml: a string variable, an event argument,
  // a file name or a message may hold markup, and a shared link (#code=) runs the verification at once (before: a DOM XSS)
  const escHtml = (t) => String(t == null ? '' : t).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;');

  const language = (${require('./playground-language.cjs')})(${JSON.stringify(require('./playground-en.json'))});
  const {ui} = language;
  const translateMessage = (${require('../packages/cli/src/display-message.cjs').createDisplay})(${JSON.stringify(require('../packages/cli/src/diagnostics-en.json')).replace(/<\/script/gi, '<\\/script')});
  const messageFor = text => translateMessage(text,document.documentElement.lang);
  const EXTRA_SAMPLES = {
    'stock.dpp': [
      'language dpp 1.0;',
      'model Stock {',
      '  var stock: int = 3;',
      '  event TAKE;',
      '  initial Store;',
      '  state Store { invariant stock >= 0; }',
      '  transition Order from Store on TAKE internal priority normal {',
      '    guard stock >= 0;',
      '    action { stock = stock - 1; }',
      '  }',
      '}'
    ].join('\\n'),
    'new-template.dpp': [
      'language dpp 1.0;',
      'model MyStateMachine {',
      '  var count: int = 0;',
      '  event START;',
      '  event STEP;',
      '  event FINISH;',
      '  event RESET;',
      '  initial Idle;',
      '',
      '  state Idle {',
      '    invariant count >= 0 AND count <= 5;',
      '  }',
      '  state Active {',
      '    invariant count >= 0 AND count <= 5;',
      '  }',
      '  state Done {',
      '    invariant count >= 0 AND count <= 5;',
      '  }',
      '',
      '  transition Start from Idle on START external to Active priority normal {',
      '    action { count = 0; }',
      '  }',
      '  transition Step from Active on STEP internal priority normal {',
      '    guard count < 5;',
      '    action { count = count + 1; }',
      '  }',
      '  transition Finish from Active on FINISH external to Done priority normal {}',
      '  transition Reset from Done on RESET external to Idle priority normal {',
      '    action { count = 0; }',
      '  }',
      '}',
    ].join('\\n'),
    'bounded-counter.dpp': [
      'language dpp 1.0;',
      'model BoundedCounter {',
      '  var count: int = 0;',
      '  event INC;',
      '  event RESET;',
      '  initial S;',
      '  state S {',
      '    invariant count >= 0 AND count <= 10;',
      '  }',
      '  transition Inc from S on INC internal priority normal {',
      '    guard count < 10;',
      '    action { count = count + 1; }',
      '  }',
      '  transition Reset from S on RESET internal priority normal {',
      '    action { count = 0; }',
      '  }',
      '}'
    ].join('\\n'),
  };
  const ALL_SAMPLES = Object.assign({}, EXTRA_SAMPLES, ${practicalJson}, dpp.SAMPLES);

  const SAMPLE_CATALOG = [
    { key: 'stock.dpp', label: '📦 在庫管理 — 4回目の注文 (stock.dpp)' },
    { key: 'pump.dpp', label: '❌ ポンプ制御 — 反例リプレイ体験 (pump.dpp)' },
    { key: 'new-template.dpp', label: '📝 新規作成 — 最小テンプレート (3状態 + 1変数)' },
    { key: 'payment-checkout.dpp', label: '💳 決済チェックアウト — 二重課金防止証明 (payment-checkout.dpp)' },
    { key: 'ai-agent-approval.dpp', label: '🤖 AI エージェント承認ゲート — 安全性証明 (ai-agent-approval.dpp)' },
    { key: 'retry-api-client.dpp', label: '🌐 リトライ API + サーキットブレーカー (retry-api-client.dpp)' },
    { key: 'bounded-counter.dpp', label: '✅ 有界カウンタ — 安全証明 + オーバーフロー無 (bounded-counter.dpp)' },
    { key: 'timed-drive.dpp', label: '⏱️ タイマー駆動ドライブ — 実数・タイムアウト証明 (timed-drive.dpp)' },
    { key: 'ethercat-master.dpp', label: '🏭 EtherCAT マスタ — 大規模階層モデル (ethercat-master.dpp)' },
    { key: 'BatteryManager.dpp', label: '🔋 バッテリー管理 — 90+ 遷移モデル (BatteryManager.dpp)' },
    { key: 'FactoryCycle.dpp', label: '🔄 工場サイクル — 4階層ネスト (FactoryCycle.dpp)' },
  ].filter((item) => ALL_SAMPLES[item.key]);

  const samplesBtn = document.getElementById('samplesBtn');
  const samplesModal = document.getElementById('samplesModal');
  const samplesList = document.getElementById('samplesList');
  const closeSamplesBtn = document.getElementById('closeSamplesBtn');
  const clearEditorBtn = document.getElementById('clearEditorBtn');
  const editor = document.getElementById('editor');
  const highlightLayer = document.getElementById('highlightLayer');
  const gutter = document.getElementById('gutter');
  const exportBtn = document.getElementById('exportBtn');
  const exportMenu = document.getElementById('exportMenu');
  const importBtn = document.getElementById('importBtn');
  const importModal = document.getElementById('importModal');
  const importInput = document.getElementById('importInput');
  const importError = document.getElementById('importError');
  const importAbstract = document.getElementById('importAbstract');
  const closeImportBtn = document.getElementById('closeImportBtn');
  const runImportBtn = document.getElementById('runImportBtn');
  const fillMermaidSample = document.getElementById('fillMermaidSample');
  const fillXstateSample = document.getElementById('fillXstateSample');
  const toggleEditorBtn = document.getElementById('toggleEditorBtn');
  const dropOverlay = document.getElementById('dropOverlay');
  const embedOpenLink = document.getElementById('embedOpenLink');
  const themeBtn = document.getElementById('themeBtn');
  const snippetSelect = document.getElementById('snippetSelect');
  const historyBtn = document.getElementById('historyBtn');
  const historyModal = document.getElementById('historyModal');
  const historyList = document.getElementById('historyList');
  const saveSnapBtn = document.getElementById('saveSnapBtn');
  const clearHistBtn = document.getElementById('clearHistBtn');
  const closeHistoryBtn = document.getElementById('closeHistoryBtn');
  let lastVerifyResult = null;
  let wideMode = false;
  let embedMode = false;
  let darkMode = false;
  let pendingReplayStep = null;
  const DRAFT_KEY = 'stateprove_playground_draft_v2';
  const HIST_KEY = 'stateprove_playground_history_v1';
  const THEME_KEY = 'stateprove_playground_theme_v1';
  const storageOptIn = document.getElementById('modelStorage');
  const optInKey = 'stateprove.saveModels';
  const eraseStatus = document.getElementById('eraseStatus');
  try { storageOptIn.checked = localStorage.getItem(optInKey) === 'yes' && !location.hash; } catch {}
  let draftTimer = null;
  let pendingShare = null;
  function storageEnabled() {
    try { return storageOptIn.checked && localStorage.getItem(optInKey) === 'yes'; }
    catch { return false; }
  }
  function updateStorageControls() {
    clearTimeout(draftTimer);
    saveSnapBtn.disabled = !storageEnabled();
  }
  updateStorageControls();
  storageOptIn.addEventListener('change', () => {
    try {
      if (storageOptIn.checked) localStorage.setItem(optInKey,'yes');
      else localStorage.removeItem(optInKey);
    } catch {
      storageOptIn.checked = false;
      eraseStatus.textContent = ui('ブラウザの保存設定を確認してください。');
    }
    updateStorageControls();
    renderHistoryModal();
  });
  document.getElementById('eraseModels').addEventListener('click', () => {
    if (!confirm(ui('編集中の内容も消去します。共有済みリンク、クリップボード、ブラウザ履歴は残ります。続けますか？'))) return;
    pendingShare = null;
    stopWorker();
    storageOptIn.checked = false;
    updateStorageControls();
    clearEditorBtn.click();
    let failed = false;
    try {
      for (const key of [optInKey,DRAFT_KEY,HIST_KEY]) localStorage.removeItem(key);
    } catch { failed = true; }
    try { history.replaceState(null,'',location.href.split('#')[0]); }
    catch { failed = true; }
    embedOpenLink.removeAttribute('href');
    renderHistoryModal();
    eraseStatus.textContent = failed ? ui('消去できない項目があります。ブラウザの設定を確認してください。') : ui('消去しました。');
  });
  function saveDraft() {
    if (!storageEnabled()) return;
    if (draftTimer) clearTimeout(draftTimer);
    draftTimer = setTimeout(() => {
      try { if (storageEnabled()) localStorage.setItem(DRAFT_KEY, editor.value); } catch {}
    }, 250);
  }
  function setTheme(dark) {
    darkMode = !!dark;
    document.documentElement.setAttribute('data-theme', darkMode ? 'dark' : 'light');
    themeBtn.textContent = darkMode ? '☀️' : '🌙';
    try { localStorage.setItem(THEME_KEY, darkMode ? 'dark' : 'light'); } catch {}
  }
  try { if (localStorage.getItem(THEME_KEY) === 'dark') setTheme(true); } catch {}
  themeBtn.addEventListener('click', () => setTheme(!darkMode));

  function loadHistory() {
    try { const arr = JSON.parse(localStorage.getItem(HIST_KEY) || '[]'); return Array.isArray(arr) ? arr : []; } catch { return []; }
  }
  function pushSnapshot(label) {
    if (!storageEnabled()) return;
    const src = editor.value;
    if (!src.trim()) return;
    const list = loadHistory();
    if (list[0] && list[0].source === src) return;
    const modelName = (cachedModel && cachedModel.name) || 'Draft';
    list.unshift({ ts: Date.now(), model: modelName, label: label || '自動保存', source: src });
    try { localStorage.setItem(HIST_KEY, JSON.stringify(list.slice(0, 20))); } catch {}
  }
  function renderHistoryModal() {
    const list = loadHistory();
    if (!list.length && !storageEnabled()) {
      historyList.textContent = ui('このページではモデルを保存していません。');
      return;
    }
    if (!list.length) {
      historyList.innerHTML = ui('<p style="margin:8px 0;font-size:12.5px;color:var(--muted);">まだ履歴がありません。形式検証を実行するか「＋ 今すぐ保存」でスナップショットが残ります。</p>');
      return;
    }
    const esc = (t) => String(t || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    historyList.innerHTML = list.map((it, idx) => {
      const dt = new Date(it.ts).toLocaleString(document.documentElement.lang, { month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit' });
      return ui\`<div class="step-row" data-hist-idx="\${idx}" style="justify-content:space-between;">
        <div><b>\${esc(it.model)}</b> <span class="pill pill-neutral" style="margin-left:4px;">\${esc(['自動保存','手動保存'].includes(it.label) ? ui(it.label) : it.label)}</span><div style="font-size:11px;color:var(--muted);margin-top:2px;">\${dt} ・ \${it.source.split('\\n').length} 行</div></div>
        <button class="btn" style="height:26px;font-size:11.5px;">復元</button>
      </div>\`;
    }).join('');
    historyList.querySelectorAll('[data-hist-idx]').forEach((row) => {
      row.addEventListener('click', () => {
        const idx = Number(row.getAttribute('data-hist-idx'));
        const it = loadHistory()[idx];
        if (!it) return;
        editor.value = it.source;
        updateGutter();
        saveDraft();
        historyModal.classList.remove('open');
        currentFocus = ''; currentSel = null; autoFit = true; lastVerifyResult = null;
        renderDiagram(null, []);
        if (cachedModel) proveBtn.click();
      });
    });
  }
  historyBtn.addEventListener('click', () => { renderHistoryModal(); historyModal.classList.add('open'); });
  closeHistoryBtn.addEventListener('click', () => historyModal.classList.remove('open'));
  historyModal.addEventListener('click', (e) => { if (e.target === historyModal) historyModal.classList.remove('open'); });
  saveSnapBtn.addEventListener('click', () => { pushSnapshot('手動保存'); renderHistoryModal(); });
  clearHistBtn.addEventListener('click', () => { try { localStorage.removeItem(HIST_KEY); } catch {} renderHistoryModal(); });

  // Editor ergonomics: Tab / Shift+Tab, Enter auto-indent, auto-close brackets, and snippets
  const SNIPPETS = {
    state: '  state NewState {\\n    invariant true;\\n  }\\n',
    transition: '  transition NewTr from SourceState on EVENT external to TargetState priority normal {\\n    guard true;\\n    action { }\\n  }\\n',
    invariant: '    invariant count >= 0 AND count <= 10;\\n',
    timer: '    timer waitTimer;\\n    entry { start MyState.waitTimer for 1000ms; }\\n    exit { cancel MyState.waitTimer; }\\n',
    enum: '  enum Mode { Idle; Active; }\\n',
  };
  snippetSelect.addEventListener('change', () => {
    const key = snippetSelect.value;
    snippetSelect.value = '';
    if (!key || !SNIPPETS[key]) return;
    const s = editor.selectionStart, e = editor.selectionEnd;
    editor.value = editor.value.slice(0, s) + SNIPPETS[key] + editor.value.slice(e);
    editor.focus();
    editor.setSelectionRange(s + SNIPPETS[key].length, s + SNIPPETS[key].length);
    updateGutter(); saveDraft(); renderDiagram(null, []);
  });
  editor.addEventListener('keydown', (e) => {
    const s = editor.selectionStart, en = editor.selectionEnd, v = editor.value;
    if (e.key === 'Tab') {
      e.preventDefault();
      if (e.shiftKey) {
        const ls = v.lastIndexOf('\\n', s - 1) + 1;
        if (v.slice(ls, ls + 2) === '  ') {
          editor.value = v.slice(0, ls) + v.slice(ls + 2);
          editor.setSelectionRange(Math.max(ls, s - 2), Math.max(ls, en - 2));
        }
      } else {
        editor.value = v.slice(0, s) + '  ' + v.slice(en);
        editor.setSelectionRange(s + 2, s + 2);
      }
      updateGutter(); saveDraft();
    } else if (e.key === 'Enter' && !e.ctrlKey && !e.metaKey) {
      const ls = v.lastIndexOf('\\n', s - 1) + 1;
      const indent = (v.slice(ls, s).match(/^\\s*/) || [''])[0];
      const extra = v[s - 1] === '{' ? '  ' : '';
      if (indent || extra) {
        e.preventDefault();
        const ins = '\\n' + indent + extra;
        editor.value = v.slice(0, s) + ins + v.slice(en);
        editor.setSelectionRange(s + ins.length, s + ins.length);
        updateGutter(); saveDraft();
      }
    } else if (['{', '(', '"'].includes(e.key) && s === en) {
      const close = e.key === '{' ? '}' : e.key === '(' ? ')' : '"';
      e.preventDefault();
      editor.value = v.slice(0, s) + e.key + close + v.slice(en);
      editor.setSelectionRange(s + 1, s + 1);
      updateGutter(); saveDraft();
    }
  });

  function setWideMode(on) {
    wideMode = !!on;
    editorCol.classList.toggle('collapsed', wideMode);
    resizer.classList.toggle('collapsed', wideMode);
    toggleEditorBtn.textContent = wideMode ? ui('◨ エディタを表示') : ui('◧ ワイド表示');
    setTimeout(() => { if (autoFit) fitView(); }, 30);
  }
  function setEmbedMode(on) {
    embedMode = !!on;
    document.body.classList.toggle('embed-mode', embedMode);
    if (embedMode) {
      embedOpenLink.href = location.origin + location.pathname + '?lang=' + document.documentElement.lang + location.hash.replace(/&view=embed\\b/, '');
    }
    setTimeout(() => { if (autoFit) fitView(); }, 30);
  }
  toggleEditorBtn.addEventListener('click', () => setWideMode(!wideMode));
  const modelStats = document.getElementById('modelStats');
  const proveBtn = document.getElementById('proveBtn');
  const stopBtn = document.getElementById('stopBtn');
  const shareBtn = document.getElementById('shareBtn');
  const helpBtn = document.getElementById('helpBtn');
  const helpModal = document.getElementById('helpModal');
  const closeHelpBtn = document.getElementById('closeHelpBtn');
  const diagramViewport = document.getElementById('diagramViewport');
  const diagramCanvas = document.getElementById('diagramCanvas');
  const inspectorCard = document.getElementById('inspectorCard');
  const breadcrumbsEl = document.getElementById('breadcrumbs');
  const routeModeEl = document.getElementById('routeMode');
  const zoomPctEl = document.getElementById('zoomPct');
  const compileStatus = document.getElementById('compileStatus');
  const dockLeft = document.getElementById('dockLeft');
  const dockReplay = document.getElementById('dockReplay');
  const stepPrevBtn = document.getElementById('stepPrevBtn');
  const stepNextBtn = document.getElementById('stepNextBtn');
  const stepCounter = document.getElementById('stepCounter');
  const openVerifyBtn = document.getElementById('openVerifyBtn');
  const verifyContent = document.getElementById('verifyContent');
  const tabVerifyBadge = document.getElementById('tabVerifyBadge');

  function loadSampleByKey(key) {
    if (!ALL_SAMPLES[key]) return;
    editor.value = ALL_SAMPLES[key];
    updateGutter();
    saveDraft();
    currentFocus = '';
    currentSel = null;
    autoFit = true;
    lastVerifyResult = null;
    resetVerificationUI();
    renderDiagram(null, []);
    samplesModal.classList.remove('open');
    if (cachedModel) proveBtn.click();
  }
  function renderSamples() {
    samplesList.innerHTML = SAMPLE_CATALOG.map((item) => ui\`<div class="step-row" data-sample-key="\${item.key}"><span>\${ui(item.label)}</span><span class="pill pill-neutral">開く</span></div>\`).join('');
    samplesList.querySelectorAll('[data-sample-key]').forEach((row) => {
      row.addEventListener('click', () => loadSampleByKey(row.getAttribute('data-sample-key')));
    });
  }
  renderSamples();
  samplesBtn.addEventListener('click', () => samplesModal.classList.add('open'));
  closeSamplesBtn.addEventListener('click', () => samplesModal.classList.remove('open'));
  samplesModal.addEventListener('click', (e) => { if (e.target === samplesModal) samplesModal.classList.remove('open'); });
  clearEditorBtn.addEventListener('click', () => {
    editor.value = '';
    updateGutter();
    try { localStorage.removeItem(DRAFT_KEY); } catch {}
    currentFocus = ''; currentSel = null; lastVerifyResult = null;
    resetVerificationUI();
    renderDiagram(null, []);
    samplesModal.classList.remove('open');
  });

  let currentFocus = '';
  let currentHighlight = null;
  let currentFired = new Set();
  let currentSel = null;
  let zoom = 1;
  let panX = 16;
  let panY = 16;
  let autoFit = true;
  let lastScene = null;
  let cachedModel = null;
  let replaySnaps = [];
  let replayIndex = -1;
  let activeWorker = null;
  let auxWorker = null, bmcWorker = null, bmcTimer = null;
  let auxStaggerTimer = null;
  let activeWorkerUrl = null;
  let workerTimer = null;

  function applyTransform() {
    diagramCanvas.style.transform = \`translate(\${Math.round(panX)}px, \${Math.round(panY)}px) scale(\${zoom})\`;
    zoomPctEl.textContent = Math.round(zoom * 100) + '%';
  }

  function fitView() {
    if (!lastScene) return;
    const vw = Math.max(240, diagramViewport.clientWidth - 32);
    const vh = Math.max(180, diagramViewport.clientHeight - 32);
    zoom = Math.max(0.35, Math.min(1.15, vw / lastScene.W, vh / lastScene.H));
    panX = Math.max(12, (diagramViewport.clientWidth - lastScene.W * zoom) / 2);
    panY = Math.max(12, (diagramViewport.clientHeight - lastScene.H * zoom) / 2);
    applyTransform();
  }

  // Drag-to-pan on diagram viewport (SML panDown style)
  let panning = false, panStartX = 0, panStartY = 0, panOriginX = 0, panOriginY = 0;
  diagramViewport.addEventListener('mousedown', (e) => {
    if (e.button !== 0 || e.target.closest('.floating-controls') || e.target.closest('.inspector-card')) return;
    panning = true;
    panStartX = e.clientX;
    panStartY = e.clientY;
    panOriginX = panX;
    panOriginY = panY;
    diagramViewport.classList.add('panning');
  });
  window.addEventListener('mousemove', (e) => {
    if (!panning) return;
    autoFit = false;
    panX = panOriginX + (e.clientX - panStartX);
    panY = panOriginY + (e.clientY - panStartY);
    applyTransform();
  });
  window.addEventListener('mouseup', () => {
    if (!panning) return;
    panning = false;
    diagramViewport.classList.remove('panning');
  });

  // Wheel zoom around cursor (SML onWheel style)
  diagramViewport.addEventListener('wheel', (e) => {
    e.preventDefault();
    autoFit = false;
    const rect = diagramViewport.getBoundingClientRect();
    const mx = e.clientX - rect.left;
    const my = e.clientY - rect.top;
    const factor = e.deltaY < 0 ? 1.12 : 0.89;
    const nextZoom = Math.max(0.25, Math.min(2.6, zoom * factor));
    panX = mx - (mx - panX) * (nextZoom / zoom);
    panY = my - (my - panY) * (nextZoom / zoom);
    zoom = nextZoom;
    applyTransform();
  }, { passive: false });

  // Jump & highlight a span in the .dpp editor (SML hlLines style)
  function jumpToCode(keyword, name) {
    const src = editor.value;
    const shortName = name ? name.slice(name.lastIndexOf('.') + 1) : '';
    const re = new RegExp('\\\\b' + keyword + '\\\\s+' + shortName.replace(/[.*+?^$()|[\\]\\\\]/g, '\\\\$&') + '\\\\b');
    const m = re.exec(src);
    if (!m) return;
    const idx = m.index;
    const lineNum = src.slice(0, idx).split('\\n').length;
    editor.focus();
    editor.setSelectionRange(idx, idx + m[0].length);
    const lineH = 19.375;
    editor.scrollTop = Math.max(0, (lineNum - 4) * lineH);
    gutter.scrollTop = editor.scrollTop;
  }

  function renderInspector() {
    if (!currentSel || !cachedModel) {
      inspectorCard.classList.remove('open');
      return;
    }
    const esc = (s) => String(s || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    let html = '';
    if (currentSel.kind === 'state') {
      const st = cachedModel.S[currentSel.id];
      if (!st) { inspectorCard.classList.remove('open'); return; }
      html = ui\`<div class="inspector-head"><span>状態: \${esc(st.id)}</span><button class="icon-btn" id="insClose">✕</button></div>\`;
      if (st.invText) html += \`<div class="inspector-row"><b>invariant</b><code class="inspector-code">\${esc(st.invText)}</code></div>\`;
      if (st.entryText) html += \`<div class="inspector-row"><b>entry</b><code class="inspector-code">\${esc(st.entryText)}</code></div>\`;
      if (st.exitText) html += \`<div class="inspector-row"><b>exit</b><code class="inspector-code">\${esc(st.exitText)}</code></div>\`;
      if (!st.invText && !st.entryText && !st.exitText) html += ui('<div class="inspector-row" style="color:var(--muted)">invariant / entry / exit なし</div>');
      html += ui\`<div style="margin-top:8px;display:flex;gap:6px;">
        <button class="btn btn-sm" id="insJump">コードへ移動</button>
        \${st.kids.length ? ui('<button class="btn btn-sm btn-primary" id="insOpen">階層を開く ›</button>') : ''}
      </div>\`;
      inspectorCard.innerHTML = html;
      inspectorCard.classList.add('open');
      document.getElementById('insClose').addEventListener('click', () => { currentSel = null; drawScene(); });
      document.getElementById('insJump').addEventListener('click', () => jumpToCode('state', st.id));
      const openB = document.getElementById('insOpen');
      if (openB) openB.addEventListener('click', () => { currentFocus = st.id; currentSel = null; autoFit = true; drawScene(); });
    } else if (currentSel.kind === 'edge' && lastScene && lastScene.E[currentSel.key]) {
      const e = lastScene.E[currentSel.key];
      html = ui\`<div class="inspector-head"><span>遷移 (\${e.ts.length}件)</span><button class="icon-btn" id="insClose">✕</button></div>\`;
      e.ts.slice(0, 4).forEach((t) => {
        html += \`<div class="inspector-row"><b>\${esc(t.id)}</b> on <code>\${esc(t.ev)}</code>\${t.guardText ? \`<code class="inspector-code">guard \${esc(t.guardText)}</code>\` : ''}\${t.actionText ? \`<code class="inspector-code">action \${esc(t.actionText)}</code>\` : ''}</div>\`;
      });
      html += ui\`<div style="margin-top:8px;"><button class="btn btn-sm" id="insJump">最初の遷移コードへ移動</button></div>\`;
      inspectorCard.innerHTML = html;
      inspectorCard.classList.add('open');
      document.getElementById('insClose').addEventListener('click', () => { currentSel = null; drawScene(); });
      document.getElementById('insJump').addEventListener('click', () => jumpToCode('transition', e.ts[0].id));
    } else {
      inspectorCard.classList.remove('open');
    }
  }

  // Main stage tab switching (scoped strictly to .stage-bar .tab-btn[data-tab])
  function switchTab(name) {
    if (!name) return;
    document.querySelectorAll('.stage-bar .tab-btn[data-tab]').forEach((b) => b.classList.toggle('active', b.dataset.tab === name));
    document.getElementById('panelDiagram').classList.toggle('active', name === 'diagram');
    document.getElementById('panelVerify').classList.toggle('active', name === 'verify');
    if (name === 'diagram' && autoFit) fitView();
  }
  document.querySelectorAll('.stage-bar .tab-btn[data-tab]').forEach((b) => b.addEventListener('click', () => switchTab(b.dataset.tab)));
  openVerifyBtn.addEventListener('click', () => switchTab('verify'));

  // Resizable Split Pane
  const resizer = document.getElementById('resizer');
  const editorCol = document.getElementById('editorCol');
  resizer.addEventListener('mousedown', (e) => {
    e.preventDefault();
    resizer.classList.add('dragging');
    const onMove = (ev) => {
      const pct = Math.min(62, Math.max(22, (ev.clientX / window.innerWidth) * 100));
      editorCol.style.width = pct + '%';
      if (autoFit) fitView();
    };
    const onUp = () => {
      resizer.classList.remove('dragging');
      window.removeEventListener('mousemove', onMove);
      window.removeEventListener('mouseup', onUp);
    };
    window.addEventListener('mousemove', onMove);
    window.addEventListener('mouseup', onUp);
  });

  function highlightDpp(src) {
    const esc = (t) => t.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    const re = /(\\/\\/[^\\n]*|\\/\\*[\\s\\S]*?\\*\\/|"(?:[^"\\\\]|\\\\.)*"|\\b(?:language|model|enum|input|var|const|event|initial|state|timer|entry|exit|invariant|transition|from|on|external|internal|to|priority|guard|action|start|for|cancel|auto|timeout|interrupt|high|normal|low)\\b|\\b(?:bool|int|real|string|duration|true|false)\\b|\\b(?:AND|OR|XOR|NOT)\\b|\\b\\d+(?:\\.\\d+)?(?:us|ms|s|min)?\\b)/g;
    let out = '', last = 0, m;
    while ((m = re.exec(src))) {
      if (m.index > last) out += esc(src.slice(last, m.index));
      const tok = m[0];
      let cls = 'hl-kw';
      if (tok.startsWith('//') || tok.startsWith('/*')) cls = 'hl-cmt';
      else if (tok.startsWith('"')) cls = 'hl-str';
      else if (/^\\d/.test(tok)) cls = 'hl-num';
      else if (/^(AND|OR|XOR|NOT)$/.test(tok)) cls = 'hl-op';
      else if (/^(bool|int|real|string|duration|true|false)$/.test(tok)) cls = 'hl-ty';
      out += \`<span class="\${cls}">\${esc(tok)}</span>\`;
      last = m.index + tok.length;
    }
    if (last < src.length) out += esc(src.slice(last));
    return out + '\\n';
  }

  function updateGutter() {
    const count = editor.value.split('\\n').length;
    let out = '';
    for (let i = 1; i <= count; i++) out += i + '\\n';
    gutter.textContent = out;
    if (highlightLayer) highlightLayer.innerHTML = highlightDpp(editor.value);
  }
  editor.addEventListener('scroll', () => {
    gutter.scrollTop = editor.scrollTop;
    if (highlightLayer) {
      highlightLayer.scrollTop = editor.scrollTop;
      highlightLayer.scrollLeft = editor.scrollLeft;
    }
  });

  // Safe static extractor for XState v5 JS/TS createMachine({ ... }) or JSON (zero eval)
  function extractXStateFromText(source) {
    const t = String(source || '').trim();
    if (!t) return null;
    if (t.startsWith('{')) {
      try {
        const j = JSON.parse(t);
        if (j && typeof j === 'object' && j.states) return j;
      } catch {}
    }
    function stripComments(s) {
      let o = '', i = 0, q = null;
      while (i < s.length) {
        const c = s[i], nx = s[i + 1];
        if (q) { o += c; if (c === '\\\\' && i + 1 < s.length) { o += nx; i += 2; continue; } if (c === q) q = null; i++; continue; }
        if (c === '"' || c === "'" || c === '\`') { q = c; o += c; i++; continue; }
        if (c === '/' && nx === '/') { while (i < s.length && s[i] !== '\\n') i++; continue; }
        if (c === '/' && nx === '*') { i += 2; while (i < s.length && !(s[i] === '*' && s[i + 1] === '/')) i++; i += 2; continue; }
        o += c; i++;
      }
      return o;
    }
    function bal(s, openIdx, oCh, cCh) {
      let d = 0, q = null;
      for (let i = openIdx; i < s.length; i++) {
        const c = s[i];
        if (q) { if (c === '\\\\') { i++; continue; } if (c === q) q = null; continue; }
        if (c === '"' || c === "'" || c === '\`') { q = c; continue; }
        if (c === oCh) d++; else if (c === cCh) { d--; if (d === 0) return s.slice(openIdx, i + 1); }
      }
      return null;
    }
    function unwrapArrow(raw) {
      const m = /^\\s*(?:\\([^)]*\\)|[A-Za-z_$][A-Za-z0-9_$]*)\\s*=>\\s*([\\s\\S]+)$/.exec(raw);
      if (!m) return null;
      let b = m[1].trim();
      if (b.startsWith('{')) return null;
      if (b.startsWith('(') && b.endsWith(')') && bal(b, 0, '(', ')') === b) b = b.slice(1, -1).trim();
      return b;
    }
    function parseValText(text) {
      const s = text.trim(); let pos = 0;
      const ws = () => { while (pos < s.length && /[\\s\\r\\n]/.test(s[pos])) pos++; };
      const str = () => { const q = s[pos++]; let o = ''; while (pos < s.length) { const c = s[pos++]; if (c === '\\\\' && pos < s.length) { o += s[pos++]; continue; } if (c === q) break; o += c; } return o; };
      const arr = () => { pos++; const a = []; while (pos < s.length) { ws(); if (s[pos] === ']') { pos++; break; } a.push(val()); ws(); if (s[pos] === ',') pos++; else if (s[pos] === ']') { pos++; break; } else break; } return a; };
      const obj = () => {
        pos++; const o = {};
        while (pos < s.length) {
          ws(); if (s[pos] === '}') { pos++; break; }
          if (s.slice(pos, pos + 3) === '...') { val(); ws(); if (s[pos] === ',') pos++; continue; }
          let k;
          if (s[pos] === '"' || s[pos] === "'" || s[pos] === '\`') k = str();
          else if (s[pos] === '[') { const b = bal(s, pos, '[', ']'); k = b || 'computed'; pos += b ? b.length : 1; }
          else { const m = /^[A-Za-z0-9_$\\-.]+/.exec(s.slice(pos)); if (!m) break; k = m[0]; pos += k.length; }
          ws();
          if (s[pos] === ':') { pos++; o[k] = val(); }
          else if (s[pos] === '(') { const p = bal(s, pos, '(', ')'); if (p) pos += p.length; ws(); if (s[pos] === '{') { const b = bal(s, pos, '{', '}'); if (b) pos += b.length; } o[k] = { __method: k }; }
          else o[k] = { __shorthand: k };
          ws(); if (s[pos] === ',') pos++; else if (s[pos] === '}') { pos++; break; } else break;
        }
        return o;
      };
      function val() {
        ws(); if (pos >= s.length) return undefined;
        const c = s[pos];
        if (c === '{') return obj();
        if (c === '[') return arr();
        if (c === '"' || c === "'" || c === '\`') return str();
        if (c === '-' || /[0-9]/.test(c)) {
          const m = /^-?\\d+(?:\\.\\d+)?/.exec(s.slice(pos));
          if (m && (!s[pos + m[0].length] || /[\\s,}\\]):;]/.test(s[pos + m[0].length]))) { pos += m[0].length; return Number(m[0]); }
        }
        if (s.slice(pos).startsWith('true') && !/[A-Za-z0-9_$]/.test(s[pos + 4] || '')) { pos += 4; return true; }
        if (s.slice(pos).startsWith('false') && !/[A-Za-z0-9_$]/.test(s[pos + 5] || '')) { pos += 5; return false; }
        if (s.slice(pos).startsWith('null') && !/[A-Za-z0-9_$]/.test(s[pos + 4] || '')) { pos += 4; return null; }
        const ma = /^assign\\s*\\(/.exec(s.slice(pos));
        if (ma) {
          const op = pos + ma[0].length - 1, fc = bal(s, op, '(', ')');
          if (fc) {
            pos = op + fc.length;
            const inn = fc.slice(1, -1).trim();
            if (inn.startsWith('{')) { try { return { type: 'assign', assignment: parseValText(inn) }; } catch {} }
            if (inn.includes('=>') || /^function\\b/.test(inn)) return { type: 'assign', assignment: inn };
            return { __expr: 'assign' + fc };
          }
        }
        const mc = /^(and|or|not)\\s*\\(/.exec(s.slice(pos));
        if (mc) {
          const op = pos + mc[0].length - 1, fc = bal(s, op, '(', ')');
          if (fc) {
            pos = op + fc.length;
            const inn = fc.slice(1, -1).trim();
            try {
              const parsedArg = parseValText(inn);
              return { type: 'xstate.' + mc[1], guards: Array.isArray(parsedArg) ? parsedArg : [parsedArg] };
            } catch {}
          }
        }
        const st = pos; let dp = 0, db = 0, dk = 0, q = null;
        while (pos < s.length) {
          const ch = s[pos];
          if (q) { if (ch === '\\\\') { pos += 2; continue; } if (ch === q) q = null; pos++; continue; }
          if (ch === '"' || ch === "'" || ch === '\`') { q = ch; pos++; continue; }
          if (ch === '(') dp++; else if (ch === ')') dp--;
          else if (ch === '{') db++; else if (ch === '}') { if (!db && !dp && !dk) break; db--; }
          else if (ch === '[') dk++; else if (ch === ']') { if (!dk && !dp && !db) break; dk--; }
          else if (ch === ',' && !dp && !db && !dk) break;
          pos++;
        }
        const raw = s.slice(st, pos).trim(), ab = unwrapArrow(raw);
        return ab !== null ? { __arrowBody: ab } : { __expr: raw };
      }
      return val();
    }
    function normArrows(node) {
      if (!node || typeof node !== 'object') return node;
      if (Array.isArray(node)) return node.map(normArrows);
      if (Object.prototype.hasOwnProperty.call(node, '__arrowBody')) return node.__arrowBody;
      const out = {};
      for (const [k, v] of Object.entries(node)) {
        if (k === 'assignment' && v && typeof v === 'object') {
          const a = {};
          for (const [ak, av] of Object.entries(v)) {
            if (av && typeof av === 'object' && Object.prototype.hasOwnProperty.call(av, '__arrowBody')) {
              const b = av.__arrowBody.trim();
              if (b === 'true') a[ak] = true; else if (b === 'false') a[ak] = false;
              else if (/^-?\\d+(?:\\.\\d+)?$/.test(b)) a[ak] = Number(b);
              else if ((b.startsWith('"') && b.endsWith('"')) || (b.startsWith("'") && b.endsWith("'"))) a[ak] = b.slice(1, -1);
              else a[ak] = b;
            } else a[ak] = av;
          }
          out[k] = a;
        } else out[k] = normArrows(v);
      }
      return out;
    }
    const clean = stripComments(t);
    // Extract optional XState v5 setup({ guards, actions, delays }) block
    let setupImpl = null;
    const setupRe = /\\bsetup\\s*\\(/g; let sm;
    while ((sm = setupRe.exec(clean))) {
      const op = sm.index + sm[0].length - 1;
      const sc = bal(clean, op, '(', ')');
      if (!sc) continue;
      const inn = sc.slice(1, -1).trim();
      if (inn.startsWith('{')) {
        try {
          const parsedSetup = normArrows(parseValText(inn));
          if (parsedSetup && typeof parsedSetup === 'object') setupImpl = parsedSetup;
        } catch {}
      }
    }
    const re = /\\bcreateMachine\\b/g; let m;
    while ((m = re.exec(clean))) {
      let i = m.index + m[0].length;
      while (i < clean.length && /\\s/.test(clean[i])) i++;
      if (clean[i] === '<') { const g = bal(clean, i, '<', '>'); if (!g) continue; i += g.length; while (i < clean.length && /\\s/.test(clean[i])) i++; }
      if (clean[i] !== '(') continue; i++;
      while (i < clean.length && /\\s/.test(clean[i])) i++;
      if (clean[i] !== '{') continue;
      const ot = bal(clean, i, '{', '}'); if (!ot) continue;
      const cfg = parseValText(ot);
      if (cfg && typeof cfg === 'object' && cfg.states) {
        const normCfg = normArrows(cfg);
        return setupImpl ? { config: normCfg, implementations: setupImpl } : normCfg;
      }
    }
    if (clean.startsWith('{')) {
      const ot = bal(clean, 0, '{', '}');
      if (ot) { const cfg = parseValText(ot); if (cfg && typeof cfg === 'object' && cfg.states) return normArrows(cfg); }
    }
    return null;
  }

  function detectForeignInput(text) {
    const t = String(text || '').trim();
    if (/^stateDiagram(?:-v2)?\\b/m.test(t)) return 'mermaid';
    if (/\\bcreateMachine\\b/.test(t) || (t.startsWith('{') && /["']?states["']?\\s*:/.test(t))) return 'xstate';
    return null;
  }

  function convertForeignToDpp(text, kind, abstractEffects) {
    if (kind === 'mermaid') {
      return { source: dpp.mermaidToDpp(text, { modelName: 'MermaidModel' }), label: 'Mermaid stateDiagram-v2' };
    }
    const cfg = extractXStateFromText(text);
    if (!cfg) throw new Error(ui('XState の createMachine({ ... }) または JSON states オブジェクトを抽出できませんでした。'));
    return {
      source: xstate.xstateToDpp(cfg, { abstractEffects: !!abstractEffects }),
      label: abstractEffects ? ui('XState v5（抽象モデルのみを検証）') : ui('XState v5（厳密モード）')
    };
  }

  // Keyboard shortcuts (Ctrl+Enter to Prove, Left/Right arrows for Replay)
  window.addEventListener('keydown', (e) => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') {
      e.preventDefault();
      if (!proveBtn.disabled) proveBtn.click();
    } else if (document.activeElement !== editor && replaySnaps.length) {
      if (e.key === 'ArrowLeft') { e.preventDefault(); selectReplayStep(replayIndex - 1); }
      if (e.key === 'ArrowRight') { e.preventDefault(); selectReplayStep(replayIndex + 1); }
    }
  });

  async function confirmShare(text, extraOpts) {
    if (!confirm(ui('URLにモデル全文が含まれ、リンクを知る人が読めます。機密情報がないことを確認しましたか？'))) return null;
    const token = pendingShare = {};
    const hash = await encodeCompressedUrl(text, extraOpts);
    return pendingShare === token && editor.value === text ? hash : null;
  }
  async function encodeCompressedUrl(text, extraOpts) {
    const o = extraOpts || {};
    let suffix = '';
    if (o.embed) suffix += '&view=embed';
    else if (wideMode) suffix += '&view=wide';
    if (darkMode) suffix += '&theme=dark';
    if (replaySnaps.length && replayIndex >= 0 && !o.omitStep) suffix += '&step=' + (replayIndex + 1);
    if (typeof CompressionStream !== 'undefined') {
      try {
        const cs = new CompressionStream('deflate-raw');
        const w = cs.writable.getWriter();
        w.write(new TextEncoder().encode(text));
        w.close();
        const buf = new Uint8Array(await new Response(cs.readable).arrayBuffer());
        let bin = '';
        for (let i = 0; i < buf.length; i++) bin += String.fromCharCode(buf[i]);
        const b64 = btoa(bin).replace(/\\+/g, '-').replace(/\\//g, '_').replace(/=+$/, '');
        return '#z=' + b64 + suffix;
      } catch {}
    }
    return '#code=' + btoa(unescape(encodeURIComponent(text))) + suffix;
  }

  async function loadFromHashAsync() {
    const h = location.hash || '';
    // Only the exact built-in demo may auto-run from a link.
    if (h === '#demo=stock') {
      editor.value = EXTRA_SAMPLES['stock.dpp'];
      return 'demo';
    }
    const wantEmbed = /[&#]view=embed\\b/.test(h);
    const wantWide = /[&#]view=wide\\b/.test(h);
    const wantDark = /[&#]theme=dark\\b/.test(h);
    const stepM = /[&#]step=(\\d+)/.exec(h);
    if (stepM) pendingReplayStep = Number(stepM[1]);
    const clean = h.replace(/&view=(?:wide|embed)\\b/g, '').replace(/&theme=(?:dark|light)\\b/g, '').replace(/&step=\\d+/g, '');
    if (wantDark) setTheme(true);
    if (clean.startsWith('#z=') && typeof DecompressionStream !== 'undefined') {
      try {
        const b64 = clean.slice(3).replace(/-/g, '+').replace(/_/g, '/');
        const bin = atob(b64);
        const bytes = new Uint8Array(bin.length);
        for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
        const ds = new DecompressionStream('deflate-raw');
        const w = ds.writable.getWriter();
        w.write(bytes);
        w.close();
        const decoded = await new Response(ds.readable).text();
        if (location.hash !== h || editor.value) return false;
        editor.value = decoded;
        if (wantEmbed) setEmbedMode(true);
        else if (wantWide) setWideMode(true);
        return 'hash';
      } catch {}
    }
    if (clean.startsWith('#code=')) {
      try {
        editor.value = decodeURIComponent(escape(atob(clean.slice(6))));
        if (wantEmbed) setEmbedMode(true);
        else if (wantWide) setWideMode(true);
        return 'hash';
      } catch {}
    }
    try {
      const draft = storageEnabled() && localStorage.getItem(DRAFT_KEY);
      if (draft && draft.trim()) {
        editor.value = draft;
        return 'draft';
      }
    } catch {}
    return false;
  }

  editor.value = '';
  updateGutter();

  function sliceSpan(src, node) {
    return node && node.span ? src.slice(node.span.start, node.span.end).trim() : '';
  }

  function buildDiagramModel(source) {
    const comp = dpp.compileDpp(source);
    if (!comp.ok) {
      const msg = (comp.diagnostics || []).map((d) => (d.code || 'ERR') + ': ' + (d.message || '')).join('\\n');
      throw new Error(msg || 'Compile error');
    }
    const ir = dpp.modelOf(source);
    const S = Object.create(null);
    const rootKids = [];
    let maxDepth = 1;
    const rawStateMap = new Map(comp.compilation.ir.states.map((s) => [s.name, s]));
    const rawTransMap = new Map(comp.compilation.ir.transitions.map((t) => [t.name, t.declaration]));

    for (const st of ir.states) {
      const depth = st.name.split('.').length;
      if (depth > maxDepth) maxDepth = depth;
      const shortName = st.name.slice(st.name.lastIndexOf('.') + 1);
      const rawS = rawStateMap.get(st.name);
      const members = (rawS && rawS.declaration && rawS.declaration.members) || [];
      const invM = members.find((m) => m.kind === 'Invariant');
      const enM = members.find((m) => m.kind === 'Lifecycle' && m.lifecycle === 'entry');
      const exM = members.find((m) => m.kind === 'Lifecycle' && m.lifecycle === 'exit');
      S[st.name] = {
        id: st.name,
        short: shortName,
        parent: st.parent || '',
        kids: [],
        initial: st.initialChild ? st.initialChild.slice(st.initialChild.lastIndexOf('.') + 1) : null,
        invText: invM ? sliceSpan(source, invM.expression) : '',
        entryText: enM ? sliceSpan(source, enM.body) : '',
        exitText: exM ? sliceSpan(source, exM.body) : '',
      };
    }
    for (const st of ir.states) {
      if (st.parent && S[st.parent]) S[st.parent].kids.push(st.name);
      else rootKids.push(st.name);
    }
    S[''] = { id: '', short: ir.name, parent: '', kids: rootKids, initial: ir.initial || (rootKids[0] || null) };
    const T = ir.transitions.map((t) => {
      const decl = rawTransMap.get(t.id) || {};
      return {
        id: t.id,
        src: t.source,
        tgt: t.target || t.source,
        ev: typeof t.trigger === 'string' ? t.trigger : (t.triggerKind || ''),
        internal: t.kind === 'internal' || !t.target,
        priority: t.rank ? t.rank[0] : 1,
        guardText: sliceSpan(source, decl.guard),
        actionText: sliceSpan(source, decl.action),
      };
    });
    const varCount = ir.values.filter((v) => v.storage === 'var').length;
    const inCount = ir.values.filter((v) => v.storage === 'input').length;
    modelStats.innerHTML = ui\`<span>状態: <b>\${ir.states.length}</b></span><span>遷移: <b>\${ir.transitions.length}</b></span><span>変数: <b>\${varCount}</b></span><span>入力: <b>\${inCount}</b></span><span>タイマー: <b>\${ir.timers.length}</b></span>\`;
    return { name: ir.name, S, T, maxDepth };
  }

  const short = (p) => (p ? p.slice(p.lastIndexOf('.') + 1) : '');
  const trunc = (s, n) => (s.length > n ? s.slice(0, Math.max(1, n - 1)) + '…' : s);
  const isAnc = (a, b) => a === '' || b === a || b.startsWith(a + '.');
  const leaves = (M, k) => { const kids = M.S[k] ? M.S[k].kids : []; return kids.length ? kids.flatMap((c) => leaves(M, c)) : [k]; };
  const subDepth = (M, k) => { const kids = M.S[k] ? M.S[k].kids : []; return kids.length ? 1 + Math.max(...kids.map((c) => subDepth(M, c))) : 0; };
  const labOf = (ts) => [...new Set(ts.map((t) => t.ev))].join(' / ');
  const sceneHelpers = {
    RC: (props) => props,
    TX: (x, y, text, size, weight, fill, anchor, op, halo) => ({ x, y, text, size, weight, fill, anchor: anchor || 'start', op: op == null ? 1 : op, halo }),
    isAnc, labOf, leaves, short, subDepth, trunc,
  };

  function renderBreadcrumbs(M) {
    breadcrumbsEl.innerHTML = '';
    const parts = currentFocus ? currentFocus.split('.') : [];
    const chain = [{ label: M.name, path: '' }];
    let acc = '';
    for (const p of parts) { acc = acc ? acc + '.' + p : p; chain.push({ label: p, path: acc }); }
    chain.forEach((item, idx) => {
      if (idx > 0) { const sep = document.createElement('span'); sep.textContent = '›'; sep.style.color = '#94a3b8'; breadcrumbsEl.appendChild(sep); }
      const btn = document.createElement('button');
      btn.className = 'crumb' + (idx === chain.length - 1 ? ' current' : '');
      btn.textContent = item.label;
      if (idx < chain.length - 1) btn.addEventListener('click', () => { currentFocus = item.path; currentSel = null; autoFit = true; drawScene(); });
      breadcrumbsEl.appendChild(btn);
    });
  }

  function svgEl(tag, attrs) {
    const el = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k, v] of Object.entries(attrs || {})) if (v !== undefined && v !== null && v !== '') el.setAttribute(k, String(v));
    return el;
  }

  function addMarkers(defs) {
    const colors = { gray: '#5b6b7c', blue: '#0b5e9e', amber: '#d08f00', purple: '#8b6fc6', light: '#9aa8b6', green: '#2d8b57', c1: '#c0392b' };
    for (const [name, color] of Object.entries(colors)) {
      const mf = svgEl('marker', { id: 'f-' + name, viewBox: '0 0 10 10', refX: '8.5', refY: '5', markerWidth: '6.5', markerHeight: '6.5', orient: 'auto-start-reverse' });
      mf.appendChild(svgEl('path', { d: 'M 0 1.2 L 9.5 5 L 0 8.8 z', fill: color }));
      defs.appendChild(mf);
      const mu = svgEl('marker', { id: 'u-' + name, viewBox: '0 0 10 10', refX: '7.5', refY: '5', markerWidth: '7', markerHeight: '7', orient: 'auto' });
      mu.appendChild(svgEl('path', { d: 'M 0.5 1.5 L 8.8 5 L 0.5 8.5 L 2.5 5 z', fill: color }));
      defs.appendChild(mu);
    }
  }

  function drawScene() {
    if (!cachedModel) return;
    const M = cachedModel;
    if (currentFocus === '' && M.S[''].kids.length === 1 && M.S[M.S[''].kids[0]].kids.length > 0) currentFocus = M.S[''].kids[0];
    if (!M.S[currentFocus]) currentFocus = '';
    renderBreadcrumbs(M);

    const mode = routeModeEl.value || 'ortho4';
    const scene = diagramScene.focusScene(
      M, currentFocus,
      {
        lang: document.documentElement.lang, sel: currentSel, act: currentHighlight, last: currentFired,
        onState: (k) => { currentSel = currentSel && currentSel.kind === 'state' && currentSel.id === k ? null : { kind: 'state', id: k }; drawScene(); if (currentSel) jumpToCode('state', k); },
        onOpen: (k) => { if (M.S[k] && M.S[k].kids.length) { currentFocus = k; currentSel = null; autoFit = true; drawScene(); } },
        onEdge: (key) => { currentSel = currentSel && currentSel.kind === 'edge' && currentSel.key === key ? null : { kind: 'edge', key }; drawScene(); },
        onPortal: (key) => { currentSel = currentSel && currentSel.kind === 'portal' && currentSel.key === key ? null : { kind: 'portal', key }; drawScene(); },
        goPath: (raw) => {
          if (M.S[raw] && M.S[raw].kids.length) currentFocus = raw;
          else if (M.S[raw] && M.S[raw].parent != null) currentFocus = M.S[raw].parent;
          currentSel = null; autoFit = true; drawScene();
        },
      },
      mode,
      (mod, f) => diagramGeometry.focusGeometry(mod, f, mode),
      sceneHelpers
    );
    lastScene = scene;

    const svg = svgEl('svg', { width: scene.W, height: scene.H, viewBox: scene.vb });
    const defs = svgEl('defs');
    addMarkers(defs);
    svg.appendChild(defs);

    const drawRect = (r) => {
      const el = svgEl('rect', {
        x: r.x, y: r.y, width: r.w, height: r.h, rx: r.rx || 0,
        fill: r.fill || 'none', stroke: r.stroke || 'none', 'stroke-width': r.sw || 0,
        'stroke-dasharray': r.dash || '', opacity: r.op == null ? 1 : r.op,
      });
      if (r.cursor) el.style.cursor = r.cursor;
      if (r.onClick) el.addEventListener('click', (ev) => { ev.stopPropagation(); r.onClick(); });
      if (r.onDbl) el.addEventListener('dblclick', (ev) => { ev.stopPropagation(); r.onDbl(); });
      svg.appendChild(el);
    };

    scene.rects1.forEach(drawRect);
    scene.paths.forEach((p) => {
      svg.appendChild(svgEl('path', {
        d: p.d, fill: 'none', stroke: p.stroke || '#5b6b7c', 'stroke-width': p.sw || 1.5,
        'stroke-dasharray': p.dash || '', 'marker-end': p.marker || '', opacity: p.op == null ? 1 : p.op,
        'stroke-linecap': 'round', 'stroke-linejoin': 'round',
      }));
    });
    scene.circles.forEach((c) => svg.appendChild(svgEl('circle', { cx: c.x, cy: c.y, r: c.r, fill: c.fill })));
    scene.rects2.forEach(drawRect);
    scene.texts.forEach((t) => {
      const el = svgEl('text', {
        x: t.x, y: t.y, 'font-size': t.size || 12, 'font-weight': t.weight || 400,
        fill: t.fill || '#1d2a36', 'text-anchor': t.anchor || 'start', opacity: t.op == null ? 1 : t.op,
        'font-family': 'system-ui, -apple-system, sans-serif',
      });
      el.style.pointerEvents = 'none';
      if (t.halo) { el.setAttribute('paint-order', 'stroke'); el.setAttribute('stroke', t.halo); el.setAttribute('stroke-width', '3.5'); }
      el.textContent = t.text;
      svg.appendChild(el);
    });

    svg.addEventListener('click', () => { if (currentSel) { currentSel = null; drawScene(); } });
    diagramCanvas.innerHTML = '';
    diagramCanvas.appendChild(svg);
    if (autoFit) fitView(); else applyTransform();
    renderInspector();
  }

  function renderDiagram(highlightState, firedIds) {
    currentHighlight = highlightState || null;
    currentFired = new Set(firedIds || []);
    if (!editor.value.trim()) {
      cachedModel = null;
      lastScene = null;
      compileStatus.className = 'pill pill-neutral';
      compileStatus.textContent = ui('待機中');
      modelStats.textContent = '';
      breadcrumbsEl.innerHTML = '';
      inspectorCard.classList.remove('open');
      diagramCanvas.innerHTML = ui\`<div class="card" style="width:540px;max-width:90vw;margin:48px 24px;text-align:center;padding:28px 24px;">
        <div style="font-size:17px;font-weight:700;color:var(--text);margin-bottom:8px;">Stateprove Playground</div>
        <p style="margin:0 0 18px;font-size:13px;line-height:1.65;color:var(--text-2);">左のエディタに <code>.dpp</code>・Mermaid・XState を書くか貼り付けてください。<br/>ファイルのドラッグ＆ドロップにも対応しています。</p>
        <div style="display:flex;gap:8px;justify-content:center;flex-wrap:wrap;">
          <button id="emptyNewBtn" class="btn btn-primary" style="height:34px;">📝 最小テンプレートから書く</button>
          <button id="emptyImportBtn" class="btn" style="height:34px;">📥 Mermaid / XState を変換</button>
          <button id="emptySamplesBtn" class="btn" style="height:34px;">📚 サンプルから試す</button>
        </div>
      </div>\`;
      const bNew = document.getElementById('emptyNewBtn');
      if (bNew) bNew.addEventListener('click', () => loadSampleByKey('new-template.dpp'));
      const bImp = document.getElementById('emptyImportBtn');
      if (bImp) bImp.addEventListener('click', () => importBtn.click());
      const bSam = document.getElementById('emptySamplesBtn');
      if (bSam) bSam.addEventListener('click', () => samplesModal.classList.add('open'));
      panX = Math.max(12, (diagramViewport.clientWidth - 588) / 2);
      panY = 12; zoom = 1; applyTransform();
      return;
    }
    try {
      cachedModel = buildDiagramModel(editor.value);
      compileStatus.className = 'pill pill-ok';
      compileStatus.textContent = ui('構文 OK');
      if (currentHighlight && cachedModel.S[currentHighlight]) {
        currentFocus = cachedModel.S[currentHighlight].parent || '';
      }
      drawScene();
    } catch (e) {
      cachedModel = null;
      modelStats.textContent = '';
      inspectorCard.classList.remove('open');
      const esc = (t) => String(t || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
      const foreign = detectForeignInput(editor.value);
      if (foreign) {
        compileStatus.className = 'pill pill-warn';
        compileStatus.textContent = foreign === 'mermaid' ? ui('Mermaid 検出') : ui('XState 検出');
        const title = foreign === 'mermaid' ? ui('📥 Mermaid (stateDiagram-v2) を検出しました') : ui('📥 XState マシン定義を検出しました');
        diagramCanvas.innerHTML = ui\`<div class="card" style="width:560px;max-width:92vw;margin:24px;border-color:var(--brand)">
          <div class="card-title" style="color:var(--brand)">\${title}</div>
          <p style="margin:0 0 12px;font-size:13px;color:var(--text-2);">ワンクリックで <code>.dpp 1.0</code> へ変換し、状態遷移図の描画と形式検証を即実行できます。</p>
          <div style="display:flex;gap:8px;flex-wrap:wrap;">
            <button id="pgConvertStrict" class="btn btn-primary" style="height:32px;font-size:12.5px;">✨ .dpp に変換して形式検証</button>
            \${foreign === 'xstate' ? ui('<button id="pgConvertAbs" class="btn" style="height:32px;font-size:12.5px;">⚡ 抽象化変換（invoke/副作用も取込）</button>') : ''}
          </div>
          <div id="pgConvertErr" style="color:var(--fail);font-size:12px;margin-top:8px;"></div>
        </div>\`;
        const doConv = (abs) => {
          try {
            const conv = convertForeignToDpp(editor.value, foreign, abs);
            editor.value = conv.source;
            updateGutter();
            currentFocus = ''; currentSel = null; autoFit = true;
            renderDiagram(null, []);
            dockLeft.innerHTML = ui\`<span class="pill pill-ok">変換完了</span><span class="dock-msg">\${esc(conv.label)} から .dpp へ変換しました。形式検証を実行します...</span>\`;
            proveBtn.click();
          } catch (ce) {
            const el = document.getElementById('pgConvertErr');
            if (el) el.textContent = ui('変換エラー: ') + (ce && ce.message ? ce.message : String(ce));
          }
        };
        const b1 = document.getElementById('pgConvertStrict');
        if (b1) b1.addEventListener('click', () => doConv(false));
        const b2 = document.getElementById('pgConvertAbs');
        if (b2) b2.addEventListener('click', () => doConv(true));
        panX = 16; panY = 16; zoom = 1; applyTransform();
        return;
      }
      compileStatus.className = 'pill pill-fail';
      compileStatus.textContent = ui('構文エラー');
      let diag = null;
      try { diag = dpp.diagnoseDpp(editor.value); } catch {}
      const list = diag && Array.isArray(diag.diagnostics) && diag.diagnostics.length ? diag.diagnostics : null;
      const itemsHtml = list
        ? list.slice(0, 6).map((d, idx) => ui\`<div style="padding:10px 0;border-top:\${idx ? '1px solid var(--border)' : 'none'}">
            <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-bottom:4px">
              <button class="btn" data-jump-start="\${d.startOffset || 0}" data-jump-end="\${Math.max((d.startOffset || 0) + 1, d.endOffset || 0)}" data-jump-line="\${d.line || 1}" style="height:24px;padding:0 8px;font-size:11.5px">L\${d.line || 1}:\${d.column || 1} へ移動</button>
              <code style="font-size:11.5px;color:var(--fail)">\${esc(d.code)}</code>
              <span style="font-size:12.5px;color:var(--text)">\${esc(messageFor(d.message))}</span>
            </div>
            \${d.didYouMean ? ui\`<div style="font-size:12px;color:var(--accent);margin-top:3px">もしかして: <b>\${esc(d.didYouMean)}</b></div>\` : ''}
            \${d.fix ? \`<div style="font-size:12px;color:var(--text-2);margin-top:3px">💡 \${esc(messageFor(d.fix))}</div>\` : ''}
          </div>\`).join('')
        : \`<pre class="code-block">\${esc(messageFor(e && e.message ? e.message : String(e)))}</pre>\`;
      const canSafeFix = !!(diag && diag.autoFix && diag.autoFix.fixes > 0);
      const needsGuess = !!(diag && diag.autoFix && diag.autoFix.needsDecision);
      const fixBar = (canSafeFix || needsGuess)
        ? \`<div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:12px;padding-top:10px;border-top:1px solid var(--border)">
            \${canSafeFix ? ui('<button id="pgAutoFixSafe" class="btn btn-primary" style="height:30px;font-size:12px">🔧 自動修正（安全）</button>') : ''}
            \${needsGuess ? ui('<button id="pgAutoFixAll" class="btn" style="height:30px;font-size:12px">✨ 誤字候補も含めて自動修正</button>') : ''}
          </div>\`
        : '';
      diagramCanvas.innerHTML = ui\`<div class="card" style="width:580px;max-width:92vw;margin:24px;border-color:var(--fail-border)"><div class="card-title" style="color:var(--fail)">コンパイルエラー</div>\${itemsHtml}\${fixBar}</div>\`;
      diagramCanvas.querySelectorAll('[data-jump-start]').forEach((btn) => {
        btn.addEventListener('click', () => {
          const s = Number(btn.getAttribute('data-jump-start')) || 0;
          const en = Number(btn.getAttribute('data-jump-end')) || (s + 1);
          const ln = Number(btn.getAttribute('data-jump-line')) || 1;
          editor.focus();
          editor.setSelectionRange(s, Math.min(editor.value.length, en));
          editor.scrollTop = Math.max(0, (ln - 4) * 19.375);
        });
      });
      const applyPgFix = (all) => {
        const res = dpp.fixDpp(editor.value, { all });
        if (res.changed) {
          editor.value = res.source;
          updateGutter();
          renderDiagram();
          dockLeft.innerHTML = ui\`<span class="pill \${res.ok ? 'pill-ok' : 'pill-warn'}">\${res.ok ? ui('自動修正完了') : ui('一部修正')}</span><span class="dock-msg">\${res.applied.length} 件の記述ミスを修復しました。</span>\`;
        }
      };
      const safeBtn = document.getElementById('pgAutoFixSafe');
      if (safeBtn) safeBtn.addEventListener('click', () => applyPgFix(false));
      const allBtn = document.getElementById('pgAutoFixAll');
      if (allBtn) allBtn.addEventListener('click', () => applyPgFix(true));
      panX = 16; panY = 16; zoom = 1; applyTransform();
    }
  }

  function resetVerificationUI() {
    replaySnaps = [];
    replayIndex = -1;
    tabVerifyBadge.textContent = '';
    dockReplay.style.display = 'none';
    dockLeft.innerHTML = ui('<span class="pill pill-neutral">待機中</span><span class="dock-msg">図を <b>ドラッグで移動</b>・<b>ホイールで拡大縮小</b>・<b>クリックで詳細確認＆コード移動</b> できます。</span>');
    verifyContent.innerHTML = ui('<div class="card"><div class="card-title">形式検証レポート</div><p style="margin:0;font-size:13px;color:var(--text-2);">まだ検証が実行されていません。上部の <b>「▶ 形式検証を実行」</b> をクリックしてください。</p></div>');
  }

  function selectReplayStep(idx) {
    if (!replaySnaps.length) return;
    replayIndex = Math.max(0, Math.min(replaySnaps.length - 1, idx));
    const item = replaySnaps[replayIndex];
    stepCounter.textContent = \`\${replayIndex + 1} / \${replaySnaps.length}\`;
    stepPrevBtn.disabled = replayIndex <= 0;
    stepNextBtn.disabled = replayIndex >= replaySnaps.length - 1;
    renderDiagram(item.snapshot.leafState, (item.result && item.result.fired) || []);
    document.querySelectorAll('.step-row[data-step]').forEach((el, i) => el.classList.toggle('active', i === replayIndex));
    const varsEl = document.getElementById('replayVarsBox');
    if (varsEl) {
      const rows = [
        ...Object.entries(item.snapshot.variables).map(([k, v]) => \`<tr><td>var \${escHtml(k)}</td><td>\${escHtml(JSON.stringify(v))}</td></tr>\`),
        ...Object.entries(item.snapshot.inputs).map(([k, v]) => \`<tr><td>input \${escHtml(k)}</td><td>\${escHtml(JSON.stringify(v))}</td></tr>\`),
      ];
      varsEl.innerHTML = ui\`<div style="margin-bottom:8px;font-size:12.5px;">現在状態: <b>\${escHtml(item.snapshot.leafState)}</b> / 時刻: <b>\${escHtml(item.snapshot.logicalTime)}</b></div>\`
        + (rows.length ? ui\`<table class="vars-table"><thead><tr><th>変数 / 入力</th><th>値</th></tr></thead><tbody>\${rows.join('')}</tbody></table>\` : ui('<p style="margin:0;font-size:12px;color:var(--muted)">変数なし</p>'));
    }
  }

  stepPrevBtn.addEventListener('click', () => selectReplayStep(replayIndex - 1));
  stepNextBtn.addEventListener('click', () => selectReplayStep(replayIndex + 1));

  function showVerificationResult(source, r, refresh = false) {
    lastVerifyResult = r;
    if (!refresh) pushSnapshot(r.result || ui('検証'));
    const ov = r.overflow ? r.overflow.result : 'N/A';
    const isOk = r.result === 'PROVED' || r.result === 'PROVED_EXACT_REALS';
    const isFail = r.result === 'FAILS';
    const verdictTitle = r.result === 'PROVED' ? ui('安全性を証明しました (PROVED)')
      : r.result === 'PROVED_EXACT_REALS' ? ui('安全性を証明しました（厳密実数 / PROVED_EXACT_REALS）')
      : isFail ? ui('反例（バグ）を発見しました (FAILS)')
      : ui\`判定不能 (\${r.result})\`;
    const incomplete = isOk && ov !== 'NONE';
    const icon = isOk && !incomplete ? '✅' : isFail ? '❌' : '⚠️';
    const pillCls = isOk && !incomplete ? 'pill-ok' : isFail ? 'pill-fail' : 'pill-warn';
    const overflowText = ov === 'NONE' ? ui('なし (NONE)') : ov === 'NOT_EXCLUDED' ? ui('安全性未確定 (NOT_EXCLUDED)') : ov === 'SKIPPED' ? ui('未検査 (SKIPPED)') : escHtml(ov);

    tabVerifyBadge.textContent = icon;
    dockLeft.innerHTML = ui\`<span class="pill \${pillCls}">\${icon} \${escHtml(r.result)}</span><span class="dock-msg"><b>\${escHtml(r.model || '')}</b> (\${r.proofMs || 0} ms) ・ 53-bit オーバーフロー: <b>\${overflowText}</b>\${r.code ? ui(' ・ ') + escHtml(r.code) : ''}</span>\`;

    let html = ui\`<div class="verdict-banner \${escHtml(r.result)}">
      <div class="verdict-icon">\${icon}</div>
      <div>
        <div class="verdict-title">\${verdictTitle}</div>
        <div class="verdict-sub">モデル: <b>\${escHtml(r.model || '')}</b> ・ 検証時間: <b>\${r.proofMs || 0} ms</b> ・ 53-bit 整数オーバーフロー: <b>\${overflowText}</b></div>
        \${r.message ? \`<div style="margin-top:6px;font-size:13px;font-weight:600;">\${r.code ? escHtml(r.code) + ': ' : ''}\${escHtml(messageFor(r.message))}</div>\` : ''}
      </div>
    </div>\`;

    const escH = (t) => String(t || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
    if (Array.isArray(r.replay) && r.replay.length) {
      const factory = dpp.createV53StepEngineFactory(source);
      const eng = factory.createSession();
      replaySnaps = [];
      for (const st of r.replay) {
        let res;
        if (st.op === 'start') res = eng.start(st.inputs || {});
        else if (st.op === 'dispatch') { if (st.inputs) eng.setInputs(st.inputs); res = eng.dispatch(st.event, st.args || {}); }
        else if (st.op === 'setInputs') res = eng.setInputs(st.inputs || {});
        else if (st.op === 'advance') res = eng.advance(st.d);
        replaySnaps.push({ step: st, result: res, snapshot: eng.snapshot() });
      }
      dockReplay.style.display = 'flex';

      // Build human-readable root-cause & how-to-fix card
      const failIdx = replaySnaps.findIndex((x) => x.step.code && x.step.code !== 'OK');
      const failItem = replaySnaps[failIdx >= 0 ? failIdx : replaySnaps.length - 1];
      const prevSnap = failIdx > 0 ? replaySnaps[failIdx - 1].snapshot : (failItem ? failItem.snapshot : null);
      const curState = prevSnap ? prevSnap.leafState : '';
      const ancestors = [];
      if (curState) {
        const segs = curState.split('.');
        for (let k = segs.length; k >= 1; k--) ancestors.push(segs.slice(0, k).join('.'));
      }
      const culpritTrs = [];
      if (cachedModel && cachedModel.T && failItem) {
        const op = failItem.step.op;
        const ev = failItem.step.event;
        for (const t of cachedModel.T) {
          if (op === 'dispatch' && t.ev === ev && ancestors.includes(t.src)) culpritTrs.push(t);
          else if (r.code === 'NON_PROGRESS_LOOP' && t.ev === 'auto') culpritTrs.push(t);
        }
      }
      let brokenState = null, brokenInv = '';
      if (r.code === 'INVARIANT_FALSE' && cachedModel && cachedModel.S) {
        const mSt = /^([A-Za-z0-9_.]+)のInvariant/.exec(String(r.message || ''));
        if (mSt && cachedModel.S[mSt[1]]) {
          brokenState = mSt[1];
          brokenInv = cachedModel.S[mSt[1]].invText || '';
        } else {
          for (const a of ancestors) {
            if (cachedModel.S[a] && cachedModel.S[a].invText) { brokenState = a; brokenInv = cachedModel.S[a].invText; break; }
          }
        }
      }
      const inputStr = failItem && failItem.snapshot && failItem.snapshot.inputs
        ? Object.entries(failItem.snapshot.inputs).map(([k, v]) => \`<code>\${escH(k)} = \${escH(JSON.stringify(v))}</code>\`).join('、')
        : '';
      let diagHtml = ui('<div class="card" style="border-color:var(--fail-border)"><div class="card-title"><span style="color:var(--fail)">🔧 原因と直し方ガイド</span><span class="pill pill-fail">') + escH(r.code || 'FAILS') + '</span></div>';
      diagHtml += '<div style="font-size:13px;line-height:1.65;color:var(--text);">';
      if (r.code === 'INVARIANT_FALSE') {
        diagHtml += ui\`<div style="margin-bottom:8px;"><b>① 破られた条件（invariant）</b>: \${brokenState ? ui\`状態 <code>\${escH(brokenState)}</code> の \` : ''}\${brokenInv ? \`<code style="background:var(--fail-bg);padding:2px 6px;border-radius:5px;color:var(--fail);font-weight:700;">\${escH(brokenInv)}</code>\` : escH(messageFor(r.message || ''))}\${brokenState ? ui\` <button class="btn" data-jump-kw="state" data-jump-name="\${escH(brokenState)}" style="height:22px;padding:0 7px;font-size:11px;margin-left:4px;">コードへ移動</button>\` : ''}</div>\`;
      } else if (r.code === 'NON_PROGRESS_LOOP') {
        diagHtml += ui('<div style="margin-bottom:8px;"><b>① 問題の内容</b>: 条件なしの <code>auto</code> 遷移が同じ状態へ無限にループしています（処理が進まず停止しません）。</div>');
      } else if (r.code === 'EVAL_DIV_ZERO') {
        diagHtml += ui('<div style="margin-bottom:8px;"><b>① 問題の内容</b>: 式の中で <b>0 による除算（/ または %）</b> が発生しました。</div>');
      } else if (r.code === 'EVAL_OVERFLOW') {
        diagHtml += ui('<div style="margin-bottom:8px;"><b>① 問題の内容</b>: 整数演算が JavaScript の 53-bit 安全範囲（±9,007,199,254,740,991）を超えました。</div>');
      } else if (r.code === 'TRANSITION_AMBIGUOUS') {
        diagHtml += ui('<div style="margin-bottom:8px;"><b>① 問題の内容</b>: 同じ優先度で複数の遷移が同時に発火可能（非決定的）になっています。</div>');
      }
      if (culpritTrs.length) {
        const t = culpritTrs[0];
        diagHtml += ui\`<div style="margin-bottom:8px;"><b>② 原因になった遷移</b>: 状態 <code>\${escH(curState || t.src)}</code> で \${failItem.step.op === 'dispatch' ? ui\`イベント <code>\${escH(failItem.step.event)}</code>\` : \`<code>\${escH(failItem.step.op)}</code>\`} が発生したとき、<code>transition \${escH(t.id)}</code>（<code>\${escH(t.src)}</code> → <code>\${escH(t.tgt)}</code>）が発火しました <button class="btn" data-jump-kw="transition" data-jump-name="\${escH(t.id)}" style="height:22px;padding:0 7px;font-size:11px;margin-left:4px;">この遷移へ移動</button>\`;
        if (inputStr) diagHtml += ui\`<div style="margin-top:4px;font-size:12px;color:var(--text-2);">違反を引き起こした入力値: \${inputStr}</div>\`;
        if (t.guardText) diagHtml += ui\`<div style="margin-top:3px;font-size:12px;color:var(--text-2);">現在の guard: <code>\${escH(t.guardText)}</code></div>\`;
        if (t.actionText) diagHtml += ui\`<div style="margin-top:3px;font-size:12px;color:var(--text-2);">実行される action: <code>\${escH(t.actionText)}</code></div>\`;
        diagHtml += '</div>';
      }
      diagHtml += ui('<div><b>③ 何を直せばよいか</b>:<ul style="margin:4px 0 0;padding-left:18px;font-size:12.5px;color:var(--text-2);">');
      if (r.code === 'INVARIANT_FALSE') {
        diagHtml += ui\`<li><b>ガードを追加する</b>: \${culpritTrs.length ? \`<code>transition \${escH(culpritTrs[0].id)}</code>\` : ui('該当遷移')} の <code>guard</code> に、違反する入力値（\${inputStr || ui('異常値')}）を弾く条件を追加してください。</li>\`;
        diagHtml += ui\`<li><b>代入値を範囲内に制限する</b>: <code>action</code> 内で \${brokenInv ? \`<code>\${escH(brokenInv)}</code>\` : 'invariant'} を超えないように <code>min(...)</code> / <code>max(...)</code> で丸めてください。</li>\`;
        diagHtml += ui\`<li><b>仕様条件を見直す</b>: その入力値が仕様上正しい場合は、\${brokenState ? ui\`<code>state \${escH(brokenState)}</code> の \` : ''}<code>invariant</code> 条件を見直してください。</li>\`;
      } else if (r.code === 'NON_PROGRESS_LOOP') {
        diagHtml += ui('<li><code>auto</code> 遷移の閉路を断つため、イベントトリガー（<code>on EVENT</code>）へ変更するか、ループ回数を制限する <code>guard</code> を追加してください。</li>');
      } else if (r.code === 'EVAL_DIV_ZERO') {
        diagHtml += ui('<li>除算を行う遷移の <code>guard</code> に「分母 != 0」の条件を追加してください。</li>');
      } else if (r.code === 'EVAL_OVERFLOW') {
        diagHtml += ui('<li>カウンタや加算を行う遷移の <code>guard</code> に上限（例: <code>count &lt; 1000</code>）を追加してください。</li>');
      } else {
        diagHtml += ui('<li>該当遷移の <code>guard</code>・<code>action</code>・<code>priority</code> を確認し、反例手順が起きないよう条件を追加してください。</li>');
      }
      diagHtml += '</ul></div></div></div>';
      html += diagHtml;

      html += ui\`<div class="card"><div class="card-title"><span>反例リプレイ手順（クリックまたは ← / → キーで状態遷移図と同期）</span><span class="pill pill-fail">\${replaySnaps.length} ステップ</span></div><div class="timeline">\`;
      replaySnaps.forEach((item, idx) => {
        const desc = item.step.op === 'start' ? 'start(' + JSON.stringify(item.step.inputs || {}) + ')'
          : item.step.op === 'dispatch' ? 'dispatch ' + item.step.event + (item.step.args && Object.keys(item.step.args).length ? ' ' + JSON.stringify(item.step.args) : '')
          : item.step.op === 'advance' ? 'advance ' + item.step.d
          : 'setInputs ' + JSON.stringify(item.step.inputs || {});
        const bad = item.step.code && item.step.code !== 'OK';
        html += \`<div class="step-row" data-step="\${idx}"><span class="step-mono">#\${idx + 1} \${escHtml(desc)}</span><span class="pill \${bad ? 'pill-fail' : 'pill-ok'}">\${escHtml(item.step.code)}</span></div>\`;
      });
      html += ui\`</div></div><div class="card"><div class="card-title">選択ステップの状態・変数スナップショット</div><div style="font-size:11.5px;color:var(--muted);margin-bottom:8px;">※ 違反ステップでは安全のため遷移がロールバックされるため、違反発生直前の状態・変数と入力値を表示しています。</div><div id="replayVarsBox"></div></div>\`;
      verifyContent.innerHTML = html;
      verifyContent.querySelectorAll('.step-row[data-step]').forEach((el) => el.addEventListener('click', () => selectReplayStep(Number(el.dataset.step))));
      verifyContent.querySelectorAll('[data-jump-kw]').forEach((btn) => {
        btn.addEventListener('click', () => jumpToCode(btn.getAttribute('data-jump-kw'), btn.getAttribute('data-jump-name')));
      });
      const initIdx = pendingReplayStep != null ? Math.max(0, Math.min(replaySnaps.length - 1, pendingReplayStep - 1)) : replaySnaps.length - 1;
      pendingReplayStep = null;
      selectReplayStep(initIdx);
    } else {
      dockReplay.style.display = 'flex';
      stepPrevBtn.style.display = 'none';
      stepNextBtn.style.display = 'none';
      stepCounter.style.display = 'none';
      // 1. Human-readable proof guarantees summary
      const ovLabel = !r.overflow ? ui('未実施')
        : r.overflow.result === 'NONE' ? ui('✅ なし（すべての整数演算が 53-bit 安全範囲 ±(2^53−1) 内）')
        : r.overflow.result === 'NOT_EXCLUDED' ? ui('⚠️ 上界未排除（無界増加の可能性あり）')
        : r.overflow.result;
      const checksHtml = ui\`<ul style="margin:0;padding-left:18px;font-size:13px;line-height:1.7;color:var(--text-2);">
        <li><b>到達可能状態の安全性</b>: 初期状態から何ステップ遷移しても、すべての <code>invariant</code> 違反・ゼロ除算・無限自動ループが発生しないことを数学的に証明しました。</li>
        <li><b>53-bit 安全整数オーバーフロー</b>: \${ovLabel}</li>
        <li><b>独立検証（check-unsat）</b>: 発見した帰納的不変条件（\${(r.invariantParts || []).length} 節）を検証器本体とは独立に再確認済みです。</li>
      </ul>\`;
      html += ui\`<div class="card"><div class="card-title"><span>何が証明されたか（サマリ）</span><span class="pill pill-ok">独立検証 OK</span></div>\${checksHtml}</div>\`;

      // 2. Declared model invariants proven to hold across all reachable states
      const stateInvs = [];
      if (cachedModel && cachedModel.S) {
        for (const st of Object.values(cachedModel.S)) {
          if (st.invText) stateInvs.push({ state: st.id, expr: st.invText });
        }
      }
      if (stateInvs.length) {
        const rows = stateInvs.map((x) => ui\`<tr><td>\${escH(x.state)}</td><td><code>\${escH(x.expr)}</code></td><td><span class="pill pill-ok">常に成立</span></td></tr>\`).join('');
        html += ui\`<div class="card"><div class="card-title"><span>常に成立することが証明されたモデル条件（invariant）</span><span class="pill pill-ok">\${stateInvs.length} 件</span></div><table class="vars-table"><thead><tr><th>状態</th><th>条件式</th><th>結果</th></tr></thead><tbody>\${rows}</tbody></table></div>\`;
      }

      // 3. Human-readable variable bounds extracted from IC3ia invariant clauses
      if (r.invariantParts && r.invariantParts.length) {
        const bounds = new Map();
        const internal = new Set(['leaf', 'phase', 'micro', 'time', 'target']);
        const parseSmtNum = (s) => {
          const mNeg = /^\\(-\\s*(\\d+(?:\\.\\d+)?)\\)$/.exec(s.trim());
          if (mNeg) return -Number(mNeg[1]);
          return /^-?\\d+(?:\\.\\d+)?$/.test(s.trim()) ? Number(s.trim()) : null;
        };
        for (const cl of r.invariantParts) {
          const m = /^\\((>=|<=|=)\\s+\\|([^|#]+)#a\\|\\s+([^)]+|\\(-\\s*\\d+(?:\\.\\d+)?\\))\\)$/.exec(cl.trim());
          if (!m) continue;
          const op = m[1], vname = m[2], num = parseSmtNum(m[3]);
          if (num === null || internal.has(vname) || vname.includes('~')) continue;
          const b = bounds.get(vname) || { min: null, max: null };
          if (op === '>=' || op === '=') b.min = b.min === null ? num : Math.max(b.min, num);
          if (op === '<=' || op === '=') b.max = b.max === null ? num : Math.min(b.max, num);
          bounds.set(vname, b);
        }
        if (bounds.size) {
          const brows = [...bounds.entries()].map(([k, b]) => {
            const rangeStr = (b.min !== null && b.max !== null)
              ? (b.min === b.max ? String(b.min) : \`\${b.min} 〜 \${b.max}\`)
              : (b.min !== null ? ui\`\${b.min} 以上\` : ui\`\${b.max} 以下\`);
            return \`<tr><td>var \${escH(k)}</td><td><b>\${escH(rangeStr)}</b></td></tr>\`;
          }).join('');
          html += ui\`<div class="card"><div class="card-title"><span>自動証明された変数の安全範囲</span><span class="pill pill-neutral">\${bounds.size} 変数</span></div><table class="vars-table"><thead><tr><th>変数</th><th>到達可能な値の範囲</th></tr></thead><tbody>\${brows}</tbody></table></div>\`;
        }
        html += ui\`<div class="card"><details><summary style="cursor:pointer;font-size:12.5px;font-weight:600;color:var(--text-2);">🔍 詳細: SMT-LIB2 帰納的不変条件の生データ（\${r.invariantParts.length} 節・研究者向け）</summary><pre class="code-block" style="margin-top:10px;max-height:260px;">\${escH(r.invariantParts.join('\\n'))}</pre></details></div>\`;
      }
      verifyContent.innerHTML = html;
    }
  }

  editor.addEventListener('input', () => { updateGutter(); saveDraft(); currentSel = null; lastVerifyResult = null; renderDiagram(null, []); });

  // Drag & Drop local file loader (.dpp / .mmd / .md / .scxml / .xml / XState .json/.ts/.js)
  let dragDepth = 0;
  window.addEventListener('dragenter', (e) => {
    if (e.dataTransfer && Array.from(e.dataTransfer.types || []).includes('Files')) {
      dragDepth++;
      dropOverlay.classList.add('active');
    }
  });
  window.addEventListener('dragover', (e) => {
    if (e.dataTransfer && Array.from(e.dataTransfer.types || []).includes('Files')) e.preventDefault();
  });
  window.addEventListener('dragleave', () => {
    dragDepth = Math.max(0, dragDepth - 1);
    if (dragDepth === 0) dropOverlay.classList.remove('active');
  });
  window.addEventListener('drop', async (e) => {
    e.preventDefault();
    dragDepth = 0;
    dropOverlay.classList.remove('active');
    const file = e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0];
    if (!file) return;
    try {
      const text = await file.text();
      const name = file.name || 'dropped';
      const lower = name.toLowerCase();
      let nextSrc = text;
      let label = name;
      if (lower.endsWith('.scxml') || lower.endsWith('.xml') || /<scxml\\b/i.test(text)) {
        nextSrc = dpp.scxmlToDpp(text, { modelName: name.replace(/\\.[^.]+$/, '') });
        label = name + ' (SCXML → .dpp)';
      } else if (lower.endsWith('.mmd') || /^stateDiagram(?:-v2)?\\b/m.test(text)) {
        nextSrc = dpp.mermaidToDpp(text, { modelName: name.replace(/\\.[^.]+$/, '') });
        label = name + ' (Mermaid → .dpp)';
      } else if (!lower.endsWith('.dpp') && detectForeignInput(text) === 'xstate') {
        const conv = convertForeignToDpp(text, 'xstate', false);
        nextSrc = conv.source;
        label = name + ' (' + conv.label + ')';
      }
      editor.value = nextSrc;
      updateGutter();
      saveDraft();
      currentFocus = ''; currentSel = null; autoFit = true; lastVerifyResult = null;
      renderDiagram(null, []);
      dockLeft.innerHTML = ui\`<span class="pill pill-ok">読込完了</span><span class="dock-msg">\${escHtml(label)} を読み込みました。形式検証を実行します...</span>\`;
      if (cachedModel) proveBtn.click();
    } catch (err) {
      dockLeft.innerHTML = ui\`<span class="pill pill-fail">読込エラー</span><span class="dock-msg">\${escHtml(err && err.message ? err.message : String(err))}</span>\`;
    }
  });
  routeModeEl.addEventListener('change', () => drawScene());
  document.getElementById('zoomInBtn').addEventListener('click', () => { autoFit = false; zoom = Math.min(2.6, +(zoom * 1.18).toFixed(2)); applyTransform(); });
  document.getElementById('zoomOutBtn').addEventListener('click', () => { autoFit = false; zoom = Math.max(0.25, +(zoom / 1.18).toFixed(2)); applyTransform(); });
  document.getElementById('zoomResetBtn').addEventListener('click', () => { autoFit = true; fitView(); });
  window.addEventListener('resize', () => { if (autoFit) fitView(); });

  // Import Modal (Mermaid / XState)
  const MERMAID_SAMPLE = 'stateDiagram-v2\\n  [*] --> Idle\\n  Idle --> Loading : FETCH\\n  Loading --> Ready : RESOLVE\\n  Loading --> Error : REJECT\\n  Error --> Loading : RETRY\\n  Ready --> Idle : RESET\\n';
  const XSTATE_SAMPLE = \`import { createMachine, assign } from 'xstate';\\n\\nexport const counterMachine = createMachine({\\n  id: 'BoundedCounter',\\n  initial: 'Active',\\n  context: { count: 0 },\\n  meta: { invariant: 'count >= 0 && count <= 3' },\\n  states: {\\n    Active: {\\n      on: {\\n        INC: {\\n          target: 'Active',\\n          guard: ({ context }) => context.count < 3,\\n          actions: assign({ count: ({ context }) => context.count + 1 }),\\n        },\\n        RESET: {\\n          target: 'Active',\\n          actions: assign({ count: 0 }),\\n        },\\n      },\\n    },\\n  },\\n});\\n\`;
  importBtn.addEventListener('click', () => { importError.textContent = ''; importModal.classList.add('open'); importInput.focus(); });
  closeImportBtn.addEventListener('click', () => importModal.classList.remove('open'));
  importModal.addEventListener('click', (e) => { if (e.target === importModal) importModal.classList.remove('open'); });
  fillMermaidSample.addEventListener('click', () => { importInput.value = MERMAID_SAMPLE; importError.textContent = ''; });
  fillXstateSample.addEventListener('click', () => { importInput.value = XSTATE_SAMPLE; importError.textContent = ''; });
  runImportBtn.addEventListener('click', () => {
    const raw = importInput.value.trim();
    if (!raw) { importError.textContent = ui('Mermaid または XState のコードを入力してください。'); return; }
    const kind = detectForeignInput(raw);
    if (!kind) { importError.textContent = ui('Mermaid (stateDiagram-v2) または XState (createMachine / JSON states) として認識できませんでした。'); return; }
    try {
      const conv = convertForeignToDpp(raw, kind, importAbstract.checked);
      editor.value = conv.source;
      updateGutter();
      currentFocus = ''; currentSel = null; autoFit = true; lastVerifyResult = null;
      importModal.classList.remove('open');
      renderDiagram(null, []);
      dockLeft.innerHTML = ui\`<span class="pill pill-ok">取込完了</span><span class="dock-msg">\${escHtml(conv.label)} から .dpp へ変換しました。形式検証を実行します...</span>\`;
      proveBtn.click();
    } catch (err) {
      importError.textContent = ui('変換エラー: ') + (err && err.message ? err.message : String(err));
    }
  });

  // Export Dropdown (SVG / PNG / Mermaid / XState / GitHub PR Markdown)
  exportBtn.addEventListener('click', (e) => { e.stopPropagation(); exportMenu.classList.toggle('open'); });
  document.addEventListener('click', () => exportMenu.classList.remove('open'));
  function downloadBlob(blob, filename) {
    const u = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = u; a.download = filename; a.click();
    setTimeout(() => URL.revokeObjectURL(u), 1000);
  }
  function flashDock(pill, msg) {
    dockLeft.innerHTML = \`<span class="pill pill-ok">\${escHtml(pill)}</span><span class="dock-msg">\${escHtml(msg)}</span>\`;
  }
  exportMenu.querySelectorAll('[data-export]').forEach((item) => {
    item.addEventListener('click', async () => {
      exportMenu.classList.remove('open');
      const kind = item.getAttribute('data-export');
      const modelName = (cachedModel && cachedModel.name) || 'model';
      try {
        if (kind === 'svg' || kind === 'png' || kind === 'copy-png') {
          const svgEl = diagramCanvas.querySelector('svg');
          if (!svgEl) { flashDock(ui('注意'), ui('出力できる状態遷移図がありません。')); return; }
          const clone = svgEl.cloneNode(true);
          clone.setAttribute('xmlns', 'http://www.w3.org/2000/svg');
          const svgText = new XMLSerializer().serializeToString(clone);
          if (kind === 'svg') {
            downloadBlob(new Blob([svgText], { type: 'image/svg+xml;charset=utf-8' }), modelName + '.svg');
            flashDock(ui('SVG 出力'), modelName + ui('.svg をダウンロードしました。'));
          } else {
            const vb = (svgEl.getAttribute('viewBox') || '0 0 800 500').split(/\\s+/).map(Number);
            const w = Math.max(400, vb[2] || 800), h = Math.max(240, vb[3] || 500);
            const img = new Image();
            const url = URL.createObjectURL(new Blob([svgText], { type: 'image/svg+xml;charset=utf-8' }));
            img.onload = () => {
              const canvas = document.createElement('canvas');
              canvas.width = w * 2; canvas.height = h * 2;
              const ctx = canvas.getContext('2d');
              ctx.fillStyle = darkMode ? '#0f172a' : '#f8fafc';
              ctx.fillRect(0, 0, canvas.width, canvas.height);
              ctx.scale(2, 2); ctx.drawImage(img, 0, 0, w, h);
              URL.revokeObjectURL(url);
              canvas.toBlob(async (b) => {
                if (!b) return;
                if (kind === 'copy-png' && navigator.clipboard && typeof ClipboardItem !== 'undefined') {
                  try {
                    await navigator.clipboard.write([new ClipboardItem({ 'image/png': b })]);
                    flashDock(ui('画像コピー済'), ui('PNG 画像をクリップボードへコピーしました（そのまま Ctrl+V で貼付可）。'));
                    return;
                  } catch {}
                }
                downloadBlob(b, modelName + '.png');
                flashDock(ui('PNG 出力'), modelName + ui('.png をダウンロードしました。'));
              });
            };
            img.src = url;
          }
        } else if (kind === 'dpp') {
          downloadBlob(new Blob([editor.value], { type: 'text/plain;charset=utf-8' }), modelName + '.dpp');
          flashDock(ui('.dpp 保存'), modelName + ui('.dpp をダウンロードしました。'));
        } else if (kind === 'mermaid') {
          const mmd = dpp.dppToMermaid(editor.value);
          if (navigator.clipboard) await navigator.clipboard.writeText(mmd);
          flashDock(ui('コピー済'), ui('Mermaid (stateDiagram-v2) コードをクリップボードへコピーしました。'));
        } else if (kind === 'xstate') {
          const xs = dpp.dppToXState(editor.value);
          if (navigator.clipboard) await navigator.clipboard.writeText(xs);
          flashDock(ui('コピー済'), ui('XState v5 コードをクリップボードへコピーしました。'));
        } else if (kind === 'embed-iframe') {
          const hash = await confirmShare(editor.value, { embed: true });
          if (!hash) return;
          const embedUrl = location.origin + location.pathname + '?lang=' + document.documentElement.lang + hash;
          const tag = '<iframe src="' + embedUrl + '" width="100%" height="520" style="border:1px solid #e2e8f0;border-radius:10px;" loading="lazy"></iframe>';
          await navigator.clipboard.writeText(tag);
          flashDock(ui('コピー済'), ui('閲覧専用埋め込み（<iframe>）コードをコピーしました。'));
        } else if (kind === 'pr-md') {
          const hash = await confirmShare(editor.value);
          if (!hash) return;
          const shareUrl = location.origin + location.pathname + '?lang=' + document.documentElement.lang + hash;
          const r = lastVerifyResult;
          const badge = !r ? ui('⏳ 未検証') : (r.result === 'PROVED' || r.result === 'PROVED_EXACT_REALS') ? '✅ PROVED' : r.result === 'FAILS' ? '❌ FAILS' : '⚠️ ' + r.result;
          const lines = [
            ui('### Stateprove 形式検証レポート: \`') + modelName + '\`',
            '',
            ui('| 項目 | 結果 |'),
            '| --- | --- |',
            ui('| 判定 | **') + badge + '**' + (r && r.proofMs !== undefined ? ' (' + r.proofMs + ' ms)' : '') + ' |',
            ui('| 53-bit オーバーフロー | ') + (r && r.overflow ? r.overflow.result : '—') + ' |',
            ui('| Playground | [ブラウザで開いて再検証](') + shareUrl + ') |',
          ];
          if (r && r.result === 'FAILS' && Array.isArray(r.replay) && r.replay.length) {
            lines.push('', ui('**確定反例 (') + r.replay.length + ' steps):**', ...r.replay.map((st, i) => (i + 1) + '. \`' + (st.op === 'dispatch' ? 'dispatch(' + st.event + ')' : st.op) + '\` → \`' + (st.code || 'OK') + '\`'));
          }
          await navigator.clipboard.writeText(lines.join('\\n'));
          flashDock(ui('コピー済'), ui('GitHub PR 貼り付け用 Markdown レポートをコピーしました。'));
        }
      } catch (err) {
        dockLeft.innerHTML = ui\`<span class="pill pill-fail">出力エラー</span><span class="dock-msg">\${escHtml(err && err.message ? err.message : String(err))}</span>\`;
      }
    });
  });

  helpBtn.addEventListener('click', () => helpModal.classList.add('open'));
  closeHelpBtn.addEventListener('click', () => helpModal.classList.remove('open'));
  helpModal.addEventListener('click', (e) => { if (e.target === helpModal) helpModal.classList.remove('open'); });
  const helpTabUsage = document.getElementById('helpTabUsage');
  const helpTabSyntax = document.getElementById('helpTabSyntax');
  const helpBodyUsage = document.getElementById('helpBodyUsage');
  const helpBodySyntax = document.getElementById('helpBodySyntax');
  helpTabUsage.addEventListener('click', () => {
    helpTabUsage.classList.add('active'); helpTabSyntax.classList.remove('active');
    helpBodyUsage.style.display = ''; helpBodySyntax.style.display = 'none';
  });
  helpTabSyntax.addEventListener('click', () => {
    helpTabSyntax.classList.add('active'); helpTabUsage.classList.remove('active');
    helpBodySyntax.style.display = ''; helpBodyUsage.style.display = 'none';
  });

  shareBtn.addEventListener('click', async () => {
    const hash = await confirmShare(editor.value);
    if (!hash) return;
    history.replaceState(null, '', hash);
    try {
      await navigator.clipboard.writeText(location.href);
      shareBtn.textContent = ui('✓ 短縮URLコピー済');
    } catch {
      shareBtn.textContent = ui('アドレスバーからコピー');
    }
    setTimeout(() => { shareBtn.textContent = ui('🔗 URL 共有'); }, 1600);
  });

  const bundleText = document.getElementById('stateprove-bundle').textContent;
  const workerCode = bundleText + \`\\nself.onmessage = function(ev) {
    const { role, source, timeoutMs, disableStallProbe } = ev.data;
    try {
      if (role === 'concrete' || role === 'bmc') {
        const M = self.Stateprove.dpp.modelOf(source);
        const factory = self.Stateprove.dpp.createV53StepEngineFactory(source);
        const search = role === 'bmc' ? self.Stateprove.core.quickBmc : self.Stateprove.core.quickConcrete;
        const r = search(M, factory, { budgetMs: timeoutMs || 1800 });
        self.postMessage({ ok: true, role, result: r });
      } else {
        const r = self.Stateprove.dpp.proveDpp(source, {
          timeoutMs: timeoutMs || 30000,
          disableStallProbe: !!disableStallProbe,
          onPhase1Proved: (info) => self.postMessage({ phase1: true, info }),
        });
        self.postMessage({ ok: true, role: 'ic3ia', result: r });
      }
    } catch (e) {
      self.postMessage({ ok: false, role: role || 'ic3ia', error: String(e && e.message ? e.message : e) });
    }
  };\`;

  function stopAuxWorker() {
    if (bmcTimer !== null) { clearTimeout(bmcTimer); bmcTimer = null; }
    if (bmcWorker) { bmcWorker.terminate(); bmcWorker = null; }
    if (auxStaggerTimer) { clearTimeout(auxStaggerTimer); auxStaggerTimer = null; }
    if (auxWorker) { auxWorker.terminate(); auxWorker = null; }
  }

  let portfolio = null;
  function stopWorker() { portfolio?.cancel(); }

  function releaseWorkers() {
    portfolio = null;
    stopAuxWorker();
    if (activeWorker) { activeWorker.terminate(); activeWorker = null; }
    if (activeWorkerUrl) { URL.revokeObjectURL(activeWorkerUrl); activeWorkerUrl = null; }
    if (workerTimer) { clearInterval(workerTimer); workerTimer = null; }
    proveBtn.disabled = false;
    stopBtn.style.display = 'none';
  }
  stopBtn.addEventListener('click', () => {
    stopWorker();
    lastVerifyResult = null;
    dockLeft.innerHTML = ui('<span class="pill pill-warn">中止</span><span class="dock-msg">検証を中止しました。</span>');
  });

  proveBtn.addEventListener('click', () => {
    stopWorker();
    stepPrevBtn.style.display = '';
    stepNextBtn.style.display = '';
    stepCounter.style.display = '';
    dockReplay.style.display = 'none';
    lastVerifyResult = null;
    proveBtn.disabled = true;
    stopBtn.style.display = '';
    const strategy = window.Stateprove.core.choosePortfolioStrategy(navigator.hardwareConcurrency || 2);
    const isParallel = strategy.mode !== 'sequential';
    const startedAt = Date.now();
    const modeLabel = () => isParallel ? ui('1+1 並列 Worker') : ui('単一 Worker');
    dockLeft.innerHTML = ui\`<span id="runLabel" class="pill pill-warn">⏳ 検証中...</span><span class="dock-msg" id="runElapsed">\${modeLabel()} で SMT + IC3ia を実行中 (0.0s)</span>\`;
    workerTimer = setInterval(() => {
      const el = document.getElementById('runElapsed');
      if (el) el.textContent = ui\`\${modeLabel()} で SMT + IC3ia を実行中 (\${((Date.now() - startedAt) / 1000).toFixed(1)}s)\`;
    }, 100);

    const source = editor.value;
    const run = window.Stateprove.createPortfolioController({
      onStartPrimary() {
        activeWorkerUrl = window.Stateprove.core.createBlobWorkerUrl(workerCode);
        const primary = activeWorker = new Worker(activeWorkerUrl);
        primary.onerror = () => { if (portfolio === run) run.error(); };
        primary.onmessage = ({data}) => {
          if (portfolio !== run) return;
          if (data.phase1) run.phase1Proved();
          else if (data.ok) run.primaryResult(data.result);
          else run.error(data);
        };
        primary.postMessage({role:'ic3ia', source, timeoutMs:30000, disableStallProbe:strategy.disableStallProbe});
      },
      onStartAux() {
        auxStaggerTimer = setTimeout(() => {
          if (portfolio === run && run.flags.auxActive) launch('concrete');
        }, strategy.staggerMs);
        if (strategy.workers.includes('bmc')) {
          bmcTimer = setTimeout(() => { if (portfolio === run) run.spawnBmc(); }, strategy.bmcDelayMs);
        }
      },
      onSpawnBmc: () => launch('bmc'),
      onStopAux: stopAuxWorker,
      onAuxDone({isBmc}) {
        if (isBmc) { bmcWorker?.terminate(); bmcWorker = null; }
        else { auxWorker?.terminate(); auxWorker = null; }
      },
      onStopAll: releaseWorkers,
      onSettled: result => showVerificationResult(source, result),
      onFailed(failure) {
        if (!failure) {
          dockLeft.textContent = ui('検証 Worker が停止しました。結果は未確定です。');
          return;
        }
        dockLeft.innerHTML = ui\`<span class="pill pill-fail">エラー</span><span class="dock-msg">\${escHtml(messageFor(failure.error))}</span>\`;
      },
    });
    portfolio = run;
    try { run.start(isParallel); }
    catch (error) { run.error({error:String(error)}); }

    function launch(role) {
      const bmc = role === 'bmc';
      try {
        const worker = new Worker(activeWorkerUrl);
        if (bmc) bmcWorker = worker;
        else auxWorker = worker;
        const current = () => portfolio === run && worker === (bmc ? bmcWorker : auxWorker);
        worker.onerror = () => { if (current()) run.auxDone(bmc); };
        worker.onmessage = ({data}) => {
          if (!current()) return;
          const r = data.result;
          if (data.ok && r?.result === 'FAILS' && r.replay?.length) run.auxFails(r);
          else run.auxDone(bmc);
        };
        worker.postMessage({role, source, timeoutMs:strategy.auxBudgetMs});
      } catch { run.auxDone(bmc); }
    }
  });

  language.change(() => {
    shareBtn.textContent = ui('🔗 URL 共有');
    renderSamples();
    setWideMode(wideMode);
    if (embedMode) setEmbedMode(true);
    const step = replayIndex;
    const result = lastVerifyResult;
    const runLabel = document.getElementById('runLabel');
    if (runLabel) runLabel.textContent = ui('⏳ 検証中...');
    if (!activeWorker) resetVerificationUI();
    renderDiagram(currentHighlight,currentFired);
    if (result && !activeWorker && cachedModel) {
      if (step >= 0) pendingReplayStep = step + 1;
      showVerificationResult(editor.value,result,true);
    }
  });

  (async () => {
    const loaded = await loadFromHashAsync();
    updateGutter();
    renderDiagram(null, []);
    if (loaded === 'draft') {
      dockLeft.innerHTML = ui('<span class="pill pill-neutral">復元済</span><span class="dock-msg">前回の編集内容を自動復元しました。形式検証を実行します...</span>');
    }
    const initialSource = editor.value;
    if (loaded !== 'hash' && cachedModel) setTimeout(() => {
      if (editor.value === initialSource && !proveBtn.disabled) proveBtn.click();
    }, 120);
  })();
})();
</script>
</body>
</html>
`;
}

const bundle = buildBundleSource();
const html = buildHtml(bundle);
const outPath = path.join(ROOT, 'packages/playground/index.html');
fs.mkdirSync(path.dirname(outPath), { recursive: true });
fs.writeFileSync(outPath, html, 'utf8');
console.log(`Built ${outPath} (${(html.length / 1024).toFixed(1)} KB, browser purity check PASSED)`);
