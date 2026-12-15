'use strict';
let vscode = null;
try {
  vscode = require('vscode');
} catch {
  // Allows unit-testing pure helper functions outside the VS Code extension host
}
const cp = require('node:child_process');
const crypto = require('node:crypto');
const path = require('node:path');
const fs = require('node:fs');
const { VsCodeVerifyMachine } = require('./vscode-verify-machine.cjs');
const { createPreviewController } = require('./vscode-preview.cjs');
const { createLiveCheckController } = require('./vscode-live-check.cjs');

function resolveCliBin(cwd) {
  const candidates = [
    path.join(cwd || '', 'packages/cli/bin/stateprove.cjs'),
    path.join(cwd || '', 'node_modules/@stateprove/cli/bin/stateprove.cjs'),
    path.resolve(__dirname, '../../packages/cli/bin/stateprove.cjs'),
  ];
  for (const p of candidates) {
    if (p && fs.existsSync(p)) return p;
  }
  return null;
}

function isDppDocument(doc) {
  if (!doc) return false;
  return doc.languageId === 'dpp' || (typeof doc.fileName === 'string' && doc.fileName.endsWith('.dpp'));
}

function getCwd(file) {
  if (vscode && vscode.workspace && vscode.workspace.workspaceFolders && vscode.workspace.workspaceFolders[0]) {
    return vscode.workspace.workspaceFolders[0].uri.fsPath;
  }
  return file ? path.dirname(file) : process.cwd();
}

function runStateproveAsync(args, cwd, input, token, timeoutMs = 60000) {
  return new Promise((resolve) => {
    const rejectRun = message => resolve({status:null, stdout:'', stderr:message,
      cancelled:false, error:new Error(message)});
    if (!vscode?.workspace.isTrusted) return rejectRun('A trusted workspace is required.');
    const bin = resolveCliBin(cwd);
    if (!bin) return rejectRun('Install the Stateprove CLI in this workspace first.');
    const env = { ELECTRON_RUN_AS_NODE: '1' };
    for (const key of ['PATH','SystemRoot','HOME','USERPROFILE','TEMP','TMP','TMPDIR','LANG','LC_ALL']) {
      if (process.env[key]) env[key] = process.env[key];
    }
    const child = cp.spawn(process.execPath, [bin, ...args], {
      cwd, shell:false, env,
      stdio: ['pipe', 'pipe', 'pipe'],
    });

    let stdout = '';
    let stderr = '';
    let cancelSub = null;
    const machine = new VsCodeVerifyMachine();
    machine.start();
    const send = (ev) => machine.dispatch(ev);

    const cleanup = () => {
      if (timer) clearTimeout(timer);
      if (cancelSub) cancelSub.dispose();
    };

    const settle = (ev, status, error) => {
      const r = send(ev);
      if (!r.ok) return;
      for (const tr of r.fired || []) {
        switch (tr) {
          case 'Spawn':
            break;
          case 'Complete':
            cleanup();
            resolve({ status, stdout, stderr, cancelled: false, error: null });
            break;
          case 'Timeout':
            try { child.kill(); } catch {}
            cleanup();
            resolve({ status: null, stdout, stderr, cancelled: false, error: new Error(`Stateprove timed out after ${timeoutMs}ms`) });
            break;
          case 'Cancel':
            try { child.kill(); } catch {}
            cleanup();
            resolve({ status: null, stdout, stderr, cancelled: true, error: null });
            break;
          case 'Fail':
            cleanup();
            resolve({ status: null, stdout, stderr, cancelled: false, error });
            break;
        }
      }
    };

    const timer = setTimeout(() => settle('TIMEOUT', null, null), timeoutMs);

    if (token && typeof token.onCancellationRequested === 'function') {
      cancelSub = token.onCancellationRequested(() => settle('CANCEL', null, null));
    }

    settle('SPAWN', null, null);

    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (chunk) => { stdout += chunk; });
    child.stderr.on('data', (chunk) => { stderr += chunk; });
    child.on('error', (err) => settle('ERROR', null, err));
    child.on('close', (code) => settle('CLOSE', code, null));

    try {
      if (input !== undefined && input !== null) {
        child.stdin.write(String(input), 'utf8');
      }
      child.stdin.end();
    } catch {}
  });
}

// ---------------------------------------------------------------------------
// Pure .dpp source location & failure-guidance helpers (unit-tested directly)
// ---------------------------------------------------------------------------

function stripLineComment(line) {
  const idx = line.indexOf('//');
  return idx >= 0 ? line.slice(0, idx) : line;
}

function indexStateBlocks(text) {
  const lines = String(text || '').split(/\r?\n/);
  const blocks = [];
  const stack = [];
  let braceDepth = 0;

  for (let i = 0; i < lines.length; i++) {
    const clean = stripLineComment(lines[i]);
    const stMatch = clean.match(/^\s*(?:parallel\s+)?state\s+([A-Za-z_][A-Za-z0-9_]*)\b/);
    let openedBlock = null;
    if (stMatch) {
      const name = stMatch[1];
      const fullPath = stack.length ? `${stack[stack.length - 1].fullPath}.${name}` : name;
      openedBlock = {
        name,
        fullPath,
        startLine: i,
        endLine: lines.length - 1,
        depth: braceDepth,
        invariants: [],
      };
      blocks.push(openedBlock);
    }

    if (stack.length) {
      const invMatch = clean.match(/^\s*invariant\s+(.+?);?\s*$/);
      if (invMatch) {
        stack[stack.length - 1].invariants.push({ line: i, expr: invMatch[1].replace(/;\s*$/, '').trim(), raw: lines[i] });
      }
    }

    for (const ch of clean) {
      if (ch === '{') {
        braceDepth++;
        if (openedBlock) {
          openedBlock.bodyDepth = braceDepth;
          stack.push(openedBlock);
          openedBlock = null;
        }
      } else if (ch === '}') {
        if (stack.length && stack[stack.length - 1].bodyDepth === braceDepth) {
          const closed = stack.pop();
          closed.endLine = i;
        }
        braceDepth = Math.max(0, braceDepth - 1);
      }
    }
  }
  return blocks;
}

function findStateBlock(text, statePath) {
  if (!statePath) return null;
  const blocks = indexStateBlocks(text);
  const exact = blocks.find((b) => b.fullPath === statePath);
  if (exact) return exact;
  const leaf = String(statePath).split('.').pop();
  return blocks.find((b) => b.name === leaf || b.fullPath.endsWith(`.${leaf}`)) || null;
}

function findStateBlockLine(text, statePath) {
  const blk = findStateBlock(text, statePath);
  return blk ? blk.startLine : -1;
}

function findInvariantLineInState(text, statePath) {
  const blk = findStateBlock(text, statePath);
  if (!blk) return null;
  if (blk.invariants.length > 0) return blk.invariants[0];
  return { line: blk.startLine, expr: null, raw: String(text || '').split(/\r?\n/)[blk.startLine] || '' };
}

function findTransitionLine(text, query) {
  const lines = String(text || '').split(/\r?\n/);
  const { id, event, fromState } = typeof query === 'string' ? { id: query } : (query || {});
  const fromLeaf = fromState ? String(fromState).split('.').pop() : null;

  let bestFallback = null;
  for (let i = 0; i < lines.length; i++) {
    const clean = stripLineComment(lines[i]);
    const trMatch = clean.match(/^\s*transition\s+([A-Za-z_][A-Za-z0-9_]*)\b(.*)$/);
    if (!trMatch) continue;
    const trId = trMatch[1];
    const rest = trMatch[2];

    if (id && trId === id) {
      return { line: i, id: trId, header: lines[i].trim() };
    }
    if (event) {
      const onMatch = rest.match(/\bon\s+([A-Za-z_][A-Za-z0-9_]*)\b/);
      if (onMatch && onMatch[1] === event) {
        const candidate = { line: i, id: trId, header: lines[i].trim() };
        const beforeOn = rest.split(/\bon\b/)[0];
        if (fromState && beforeOn.includes(fromState)) {
          return candidate;
        }
        // the name as text, not as a pattern (a * or . in it threw a SyntaxError or matched other names)
        if (fromLeaf && new RegExp(`(^|[^A-Za-z0-9_.])${fromLeaf.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}($|[^A-Za-z0-9_])`).test(beforeOn)) {
          return candidate;
        }
        if (!bestFallback) bestFallback = candidate;
      }
    }
  }
  return bestFallback;
}

function extractBlockBody(text, startLine) {
  const lines = String(text || '').split(/\r?\n/);
  if (startLine < 0 || startLine >= lines.length) return '';
  let depth = 0;
  let started = false;
  const out = [];
  for (let i = startLine; i < lines.length; i++) {
    const line = lines[i];
    out.push(line);
    const clean = stripLineComment(line);
    for (const ch of clean) {
      if (ch === '{') { depth++; started = true; }
      else if (ch === '}') { depth--; }
    }
    if (started && depth <= 0) break;
    if (!started && clean.includes(';')) break;
  }
  return out.join('\n');
}

function buildFailureAnalysis(text, parsed) {
  const lines = String(text || '').split(/\r?\n/);
  const message = String(parsed && parsed.message || 'Counterexample confirmed');
  const code = String(parsed && parsed.code || 'FAILS');
  const replay = Array.isArray(parsed && parsed.replay) ? parsed.replay : [];

  const invStateMatch = message.match(/^([\w.]+)のInvariant/);
  const brokenState = invStateMatch ? invStateMatch[1] : null;
  const invHit = brokenState ? findInvariantLineInState(text, brokenState) : null;

  const startStep = replay.find((st) => st.op === 'start') || null;
  const failingStep = [...replay].reverse().find((st) => st.code && st.code !== 'OK') || replay[replay.length - 1] || null;
  const prevOkStep = replay.length >= 2 ? replay[replay.length - 2] : null;
  const fromState = (prevOkStep && prevOkStep.state) || (failingStep && failingStep.state) || null;

  let culpritTransition = null;
  if (failingStep && failingStep.op === 'dispatch' && failingStep.event) {
    culpritTransition = findTransitionLine(text, { event: failingStep.event, fromState });
  }

  let diagnosticLine = 0;
  if (invHit && invHit.line >= 0) diagnosticLine = invHit.line;
  else if (culpritTransition && culpritTransition.line >= 0) diagnosticLine = culpritTransition.line;
  else if (brokenState) {
    const stLine = findStateBlockLine(text, brokenState);
    if (stLine >= 0) diagnosticLine = stLine;
  }

  const lineText = lines[diagnosticLine] || '';
  const startCol = Math.max(0, lineText.search(/\S/));
  const endCol = Math.max(startCol + 1, lineText.length);

  const reportLines = [];
  reportLines.push('--- 失敗の原因と直し方 ---');
  if (brokenState && invHit && invHit.expr) {
    reportLines.push(`  破られた不変条件: 状態 ${brokenState} の invariant ${invHit.expr}; (L${invHit.line + 1})`);
  } else {
    reportLines.push(`  失敗内容: [${code}] ${message}`);
  }
  if (failingStep) {
    const opDesc = failingStep.op === 'dispatch'
      ? `イベント ${failingStep.event} の遷移`
      : failingStep.op === 'advance'
        ? `${failingStep.d}ms の時間経過`
        : `${failingStep.op} 初期化時`;
    reportLines.push(`  きっかけの操作: ${opDesc}${culpritTransition ? ` (${culpritTransition.id}, L${culpritTransition.line + 1})` : ''}`);
  }
  if (startStep && startStep.inputs && Object.keys(startStep.inputs).length > 0) {
    const inpStr = Object.entries(startStep.inputs).map(([k, v]) => `${k}=${JSON.stringify(v)}`).join(', ');
    reportLines.push(`  反例となった入力値: ${inpStr}`);
  }
  if (culpritTransition) {
    const trBody = extractBlockBody(text, culpritTransition.line);
    const guardMatch = trBody.match(/\bguard\s+([^;]+);/);
    const actionBlockMatches = [...trBody.matchAll(/\baction\s*\{([^}]+)\}/g)].map((m) => m[1].trim().replace(/\s+/g, ' '));
    const actionInlineMatches = [...trBody.matchAll(/\baction\s+([^{;]+);/g)].map((m) => m[1].trim());
    const actions = [...actionBlockMatches, ...actionInlineMatches];
    if (guardMatch) reportLines.push(`  現在の guard: ${guardMatch[1].trim()}`);
    if (actions.length) reportLines.push(`  実行される action: ${actions.join(' / ')}`);
  }
  reportLines.push('  ※ 違反が起きると状態遷移はロールバックされるため、スナップショット上の変数は遷移前の値が表示されます。');
  reportLines.push('  修正の選択肢:');
  reportLines.push('    1. 遷移の guard を強化して、危険な入力値や状態では遷移させない');
  reportLines.push('    2. 遷移の action の計算・代入値を安全な範囲に収める');
  reportLines.push('    3. 仕様として許容する値であれば、invariant の条件式を見直す');

  const shortCause = brokenState && invHit && invHit.expr
    ? `状態 ${brokenState} の不変条件 (${invHit.expr}) に違反`
    : `${code}: ${message}`;
  const shortTrigger = failingStep && failingStep.op === 'dispatch'
    ? ` — ${failingStep.event} 遷移時に失敗`
    : '';
  const diagnosticMessage = `${shortCause}${shortTrigger}（詳細は Output「Stateprove」を参照）`;

  return {
    brokenState,
    invHit,
    culpritTransition,
    diagnosticLine,
    startCol,
    endCol,
    diagnosticMessage,
    reportLines,
  };
}

// ---------------------------------------------------------------------------
// Live SVG Preview Webview shell (single reusable panel, pan/zoom + click-to-jump)
// ---------------------------------------------------------------------------

function buildPreviewHtml() {
  const nonce = crypto.randomBytes(16).toString('base64');
  return `<!DOCTYPE html>
<html lang="ja">
<head>
<meta charset="UTF-8">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; img-src data:; style-src 'unsafe-inline'; script-src 'nonce-${nonce}';">
<style>
  :root {
    color-scheme: light dark;
  }
  body {
    margin: 0;
    background: var(--vscode-editor-background, #0f172a);
    color: var(--vscode-editor-foreground, #e2e8f0);
    font-family: var(--vscode-font-family, system-ui, sans-serif);
    overflow: hidden;
    display: flex;
    flex-direction: column;
    height: 100vh;
    user-select: none;
  }
  .bar {
    display: flex;
    gap: 8px;
    align-items: center;
    padding: 6px 12px;
    background: var(--vscode-editorWidget-background, #1e293b);
    border-bottom: 1px solid var(--vscode-panel-border, #334155);
    font-size: 12px;
    flex-shrink: 0;
  }
  .bar .title {
    font-weight: 600;
    margin-right: auto;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .bar .hint {
    opacity: 0.7;
    font-size: 11px;
  }
  button {
    background: var(--vscode-button-secondaryBackground, #334155);
    color: var(--vscode-button-secondaryForeground, #f8fafc);
    border: 1px solid var(--vscode-panel-border, #475569);
    border-radius: 4px;
    padding: 2px 8px;
    cursor: pointer;
    font-size: 12px;
  }
  button:hover {
    background: var(--vscode-button-secondaryHoverBackground, #475569);
  }
  .stage {
    flex: 1;
    overflow: hidden;
    position: relative;
    cursor: grab;
    display: flex;
    align-items: center;
    justify-content: center;
  }
  .stage.dragging {
    cursor: grabbing;
  }
  #wrap {
    transform-origin: center center;
    will-change: transform;
  }
  #wrap svg {
    display: block;
    max-width: none;
  }
  #wrap .sp-node[data-id],
  #wrap .sp-edge[data-id] {
    cursor: pointer;
  }
  #wrap .sp-node[data-id]:hover rect,
  #wrap .sp-node[data-id]:hover path {
    filter: brightness(1.08);
  }
  .error-box {
    max-width: 520px;
    padding: 14px 16px;
    border-radius: 8px;
    border: 1px solid var(--vscode-inputValidation-errorBorder, #ef4444);
    background: var(--vscode-inputValidation-errorBackground, rgba(239, 68, 68, 0.12));
    font-size: 12px;
    white-space: pre-wrap;
    line-height: 1.5;
    user-select: text;
  }
</style>
</head>
<body>
  <div class="bar">
    <span class="title" id="title">Stateprove Diagram</span>
    <span class="hint">クリックで該当行へジャンプ / ドラッグ移動・ホイール拡大</span>
    <button id="btnZoomIn" title="拡大">＋</button>
    <button id="btnZoomOut" title="縮小">－</button>
    <button id="btnReset" title="表示をリセット">Reset</button>
  </div>
  <div class="stage" id="stage">
    <div id="wrap"></div>
  </div>
  <script nonce="${nonce}">
    const vscodeApi = acquireVsCodeApi();
    const stage = document.getElementById('stage');
    const wrap = document.getElementById('wrap');
    const titleEl = document.getElementById('title');

    let scale = 1;
    let tx = 0;
    let ty = 0;
    let dragging = false;
    let moved = false;
    let startX = 0;
    let startY = 0;

    function applyTransform() {
      wrap.style.transform = 'translate(' + tx + 'px,' + ty + 'px) scale(' + scale + ')';
    }
    function zoom(factor) {
      scale = Math.max(0.2, Math.min(5, scale * factor));
      applyTransform();
    }
    function resetView() {
      scale = 1;
      tx = 0;
      ty = 0;
      applyTransform();
    }

    document.getElementById('btnZoomIn').addEventListener('click', () => zoom(1.2));
    document.getElementById('btnZoomOut').addEventListener('click', () => zoom(1 / 1.2));
    document.getElementById('btnReset').addEventListener('click', resetView);

    stage.addEventListener('wheel', (ev) => {
      ev.preventDefault();
      zoom(ev.deltaY < 0 ? 1.12 : 1 / 1.12);
    }, { passive: false });

    stage.addEventListener('mousedown', (ev) => {
      if (ev.button !== 0) return;
      dragging = true;
      moved = false;
      startX = ev.clientX - tx;
      startY = ev.clientY - ty;
      stage.classList.add('dragging');
    });
    window.addEventListener('mousemove', (ev) => {
      if (!dragging) return;
      const nx = ev.clientX - startX;
      const ny = ev.clientY - startY;
      if (Math.abs(nx - tx) > 3 || Math.abs(ny - ty) > 3) moved = true;
      tx = nx;
      ty = ny;
      applyTransform();
    });
    window.addEventListener('mouseup', () => {
      dragging = false;
      stage.classList.remove('dragging');
    });

    wrap.addEventListener('click', (ev) => {
      if (moved) return;
      const node = ev.target.closest('.sp-node[data-id]');
      if (node) {
        vscodeApi.postMessage({ type: 'jump', kind: 'state', id: node.getAttribute('data-id') });
        return;
      }
      const edge = ev.target.closest('.sp-edge[data-id]');
      if (edge) {
        vscodeApi.postMessage({ type: 'jump', kind: 'transition', id: edge.getAttribute('data-id') });
      }
    });

    window.addEventListener('message', (event) => {
      const msg = event.data;
      if (!msg || msg.type !== 'updateSvg') return;
      if (msg.title) titleEl.textContent = msg.title;
      if (msg.svg) {
        wrap.innerHTML = msg.svg;
      } else if (msg.error) {
        const div = document.createElement('div');
        div.className = 'error-box';
        div.textContent = msg.error;
        wrap.innerHTML = '';
        wrap.appendChild(div);
      }
    });
  </script>
</body>
</html>`;
}

// ---------------------------------------------------------------------------
// VS Code Extension Lifecycle
// ---------------------------------------------------------------------------

function xstateArgs(file, hasConfig) {
  if (!/\.(ts|cjs)$/.test(file) || file.endsWith('.d.ts')) throw new Error('Open a .ts or .cjs machine');
  if (hasConfig) return [file, '--explore', file.replace(/\.(ts|cjs)$/, '.json'), '--trace-html'];
  if (!file.endsWith('.ts')) throw new Error('A sibling .json exploration file is required');
  return ['verify', file, '--trace-html'];
}

async function verifyXState() {
  const doc = vscode.window.activeTextEditor?.document;
  if (!doc || !vscode.workspace.isTrusted || doc.uri.scheme !== 'file' || doc.isDirty) {
    return vscode.window.showWarningMessage('Stateprove: 信頼済みワークスペースで保存済みのマシンを開いてください。');
  }
  const file = doc.fileName;
  const cwd = vscode.workspace.getWorkspaceFolder(doc.uri)?.uri.fsPath;
  if (!cwd || !resolveCliBin(cwd)) return vscode.window.showErrorMessage('Stateprove: workspace CLI not found');
  try {
    const args = xstateArgs(file, fs.existsSync(file.replace(/\.(ts|cjs)$/, '.json')));
    const res = await vscode.window.withProgress({
      location: vscode.ProgressLocation.Notification, title: 'Stateprove: ' + path.basename(file), cancellable: true,
    }, (_, token) => runStateproveAsync(args, cwd, null, token));
    if (res.cancelled) return;
    if (res.error || !res.stdout.startsWith('<!doctype html>')) {
      throw new Error(res.stderr || res.error?.message || 'No HTML report');
    }
    const panel = vscode.window.createWebviewPanel('stateproveXState', 'Stateprove · ' + path.basename(file),
      vscode.ViewColumn.Beside, { enableScripts: false, localResourceRoots: [] });
    panel.webview.html = res.stdout;
  } catch (error) { vscode.window.showErrorMessage('Stateprove: ' + error.message); }
}

function activate(context) {
  if (!vscode?.workspace.isTrusted) return;
  const diagnostics = vscode.languages.createDiagnosticCollection('stateprove');
  const output = vscode.window.createOutputChannel('Stateprove');
  const statusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 100);
  statusBar.command = 'stateprove.verify';
  statusBar.tooltip = 'クリックして Stateprove 形式検証を実行 (Ctrl+Alt+V)';
  context.subscriptions.push(diagnostics, output, statusBar);

  let previewPanel = null;
  let previewDocUri = null;

  const liveCheck = createLiveCheckController({
    onCheck: async ({ doc, seq }) => {
      if (!isDppDocument(doc)) return;
      const res = await runStateproveAsync(['check', '--stdin', '--json'], getCwd(doc.fileName), doc.getText(), null, 15000);
      liveCheck.checkDone(seq, { doc, res });
    },
    onApplyResult: ({ doc, res }) => {
      if (!res.stdout) return;
      try {
        const parsed = JSON.parse(res.stdout);
        if (parsed.ok) {
          diagnostics.delete(doc.uri);
          if (vscode.window.activeTextEditor && vscode.window.activeTextEditor.document.uri.toString() === doc.uri.toString()) {
            updateStatusBar('idle');
          }
          return;
        }
        const items = (parsed.diagnostics || []).map((d) => {
          const line = Math.max(0, (d.line || 1) - 1);
          const col = Math.max(0, (d.column || 1) - 1);
          const len = Math.max(1, (d.endOffset || 0) - (d.startOffset || 0));
          const range = new vscode.Range(line, col, line, col + len);
          const extra = [];
          if (d.didYouMean) extra.push(`Did you mean: ${d.didYouMean}`);
          if (d.fix) extra.push(d.fix);
          const text = `[${d.code}] ${d.message}` + (extra.length ? ` — ${extra.join(' / ')}` : '');
          const diag = new vscode.Diagnostic(range, text, vscode.DiagnosticSeverity.Error);
          diag.source = 'stateprove';
          diag.code = d.code;
          return diag;
        });
        diagnostics.set(doc.uri, items);
        if (vscode.window.activeTextEditor && vscode.window.activeTextEditor.document.uri.toString() === doc.uri.toString()) {
          updateStatusBar('syntaxError', `${items.length}件`);
        }
      } catch {}
    },
  });

  const previewCtrl = createPreviewController({
    onCreatePanel: () => {
      previewPanel = vscode.window.createWebviewPanel(
        'stateprovePreview',
        'Stateprove Diagram',
        vscode.ViewColumn.Beside,
        { enableScripts: true, localResourceRoots: [], retainContextWhenHidden: true }
      );
      previewPanel.webview.html = buildPreviewHtml();
      previewPanel.onDidDispose(() => {
        previewCtrl.dispose();
      });
      previewPanel.webview.onDidReceiveMessage((msg) => {
        if (msg && msg.type === 'jump') {
          jumpToElement(msg.kind, msg.id);
        }
      });
    },
    onRevealPanel: () => {
      if (previewPanel) previewPanel.reveal(vscode.ViewColumn.Beside, true);
    },
    onRender: async ({ doc, seq }) => {
      if (!isDppDocument(doc)) return;
      previewDocUri = doc.uri;
      const title = `Stateprove Diagram — ${path.basename(doc.fileName)}`;
      const res = await runStateproveAsync(['--stdin', '--to-svg'], getCwd(doc.fileName), doc.getText(), null, 15000);
      previewCtrl.renderDone(seq, { title, res });
    },
    onPostResult: ({ title, res }) => {
      if (!previewPanel) return;
      if (res.status === 0 && res.stdout && res.stdout.includes('<svg')) {
        previewPanel.webview.postMessage({ type: 'updateSvg', title, svg: res.stdout });
      } else {
        previewPanel.webview.postMessage({
          type: 'updateSvg',
          title,
          error: (res.stderr || res.stdout || 'SVG プレビューを生成できませんでした（構文エラーを確認してください）').trim(),
        });
      }
    },
    onDispose: () => {
      previewPanel = null;
      previewDocUri = null;
    },
  });

  context.subscriptions.push({ dispose: () => { liveCheck.dispose(); previewCtrl.dispose(); } });

  function updateStatusBar(state, detail) {
    const editor = vscode.window.activeTextEditor;
    if (!editor || !isDppDocument(editor.document)) {
      statusBar.hide();
      return;
    }
    if (state === 'running') {
      statusBar.text = '$(sync~spin) Stateprove: 検証中...';
      statusBar.backgroundColor = undefined;
    } else if (state === 'proved') {
      statusBar.text = `$(pass) Stateprove: PROVED${detail ? ` (${detail})` : ''}`;
      statusBar.backgroundColor = undefined;
    } else if (state === 'fails') {
      statusBar.text = '$(error) Stateprove: FAILS';
      statusBar.backgroundColor = new vscode.ThemeColor('statusBarItem.errorBackground');
    } else if (state === 'syntaxError') {
      statusBar.text = `$(warning) Stateprove: 構文エラー${detail ? ` (${detail})` : ''}`;
      statusBar.backgroundColor = new vscode.ThemeColor('statusBarItem.warningBackground');
    } else {
      statusBar.text = '$(shield) Stateprove: 検証';
      statusBar.backgroundColor = undefined;
    }
    statusBar.show();
  }

  function runCheckDiagnostics(document) {
    if (!isDppDocument(document)) return;
    liveCheck.checkNow(document);
  }

  function updatePreviewForDocument(document) {
    if (!previewCtrl.isOpen || !isDppDocument(document)) return;
    previewCtrl.refresh(document);
  }

  async function jumpToElement(kind, id) {
    if (!previewDocUri || !id) return;
    const doc = await vscode.workspace.openTextDocument(previewDocUri);
    const text = doc.getText();
    let targetLine = -1;
    if (kind === 'state') {
      targetLine = findStateBlockLine(text, id);
    } else if (kind === 'transition') {
      const hit = findTransitionLine(text, { id });
      if (hit) targetLine = hit.line;
    }
    if (targetLine < 0) return;

    const existingEditor = vscode.window.visibleTextEditors.find(
      (ed) => ed.document.uri.toString() === previewDocUri.toString()
    );
    const editor = await vscode.window.showTextDocument(doc, {
      viewColumn: existingEditor ? existingEditor.viewColumn : vscode.ViewColumn.One,
      preserveFocus: false,
    });
    const lineObj = doc.lineAt(Math.min(targetLine, doc.lineCount - 1));
    const range = new vscode.Range(lineObj.range.start, lineObj.range.end);
    editor.selection = new vscode.Selection(range.start, range.start);
    editor.revealRange(range, vscode.TextEditorRevealType.InCenter);
  }

  async function applyFixCommand(all) {
    const editor = vscode.window.activeTextEditor;
    if (!editor || !isDppDocument(editor.document)) {
      vscode.window.showWarningMessage('Stateprove: .dpp ファイルを開いてから実行してください。');
      return;
    }
    const file = editor.document.fileName;
    const args = ['fix', '--stdin', '--json'];
    if (all) args.push('--all');
    const res = await runStateproveAsync(args, getCwd(file), editor.document.getText(), null, 15000);
    try {
      const parsed = JSON.parse(res.stdout);
      if (parsed.changed && typeof parsed.source === 'string') {
        const fullRange = new vscode.Range(
          editor.document.positionAt(0),
          editor.document.positionAt(editor.document.getText().length)
        );
        await editor.edit((eb) => eb.replace(fullRange, parsed.source));
        await runCheckDiagnostics(editor.document);
        vscode.window.showInformationMessage(
          `Stateprove: ${parsed.applied.length} 件を修正しました${parsed.remaining.length ? `（残り ${parsed.remaining.length} 件）` : '（エラー 0 件）'}`
        );
      } else if (parsed.ok) {
        vscode.window.showInformationMessage('Stateprove: 修正が必要なエラーはありません。');
      } else if (parsed.needsDecision && !all) {
        vscode.window.showWarningMessage('Stateprove: 誤字候補の自動修正には "Fix .dpp Syntax & Typos (Include Guesses)" を実行してください。');
      } else {
        vscode.window.showWarningMessage('Stateprove: 自動修正できる項目が見つかりませんでした。');
      }
    } catch {
      output.show(true);
      output.appendLine(res.stderr || res.stdout || 'Failed to run Stateprove fix');
    }
  }

  // Live diagnostics & live preview updates on open, edit (400ms debounce), save, and editor switch
  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((doc) => runCheckDiagnostics(doc)),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      runCheckDiagnostics(doc);
      if (previewPanel && isDppDocument(doc)) updatePreviewForDocument(doc);
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (!isDppDocument(ev.document)) return;
      liveCheck.edit(ev.document);
      if (previewCtrl.isOpen) previewCtrl.edit(ev.document);
    }),
    vscode.window.onDidChangeActiveTextEditor((editor) => {
      if (editor && isDppDocument(editor.document)) {
        updateStatusBar('idle');
        if (previewPanel) updatePreviewForDocument(editor.document);
      } else {
        statusBar.hide();
      }
    }),
    vscode.languages.registerDocumentFormattingEditProvider('dpp', {
      async provideDocumentFormattingEdits(document) {
        const res = await runStateproveAsync(['fmt', '--stdin'], getCwd(document.fileName), document.getText(), null, 15000);
        if (res.status === 0 && res.stdout && res.stdout !== document.getText()) {
          const fullRange = new vscode.Range(
            document.positionAt(0),
            document.positionAt(document.getText().length)
          );
          return [vscode.TextEdit.replace(fullRange, res.stdout)];
        }
        return [];
      },
    }),
    vscode.languages.registerCodeActionsProvider('dpp', {
      provideCodeActions(_document, _range, ctx) {
        if (!ctx.diagnostics.some((d) => d.source === 'stateprove')) return [];
        const safeAction = new vscode.CodeAction('Stateprove: .dpp の構文・記述ミスを自動修正（安全）', vscode.CodeActionKind.QuickFix);
        safeAction.command = { command: 'stateprove.fix', title: safeAction.title };
        const allAction = new vscode.CodeAction('Stateprove: .dpp の誤字候補も含めて自動修正（--all）', vscode.CodeActionKind.QuickFix);
        allAction.command = { command: 'stateprove.fixAll', title: allAction.title };
        return [safeAction, allAction];
      },
    })
  );

  if (vscode.window.activeTextEditor && isDppDocument(vscode.window.activeTextEditor.document)) {
    updateStatusBar('idle');
    runCheckDiagnostics(vscode.window.activeTextEditor.document);
  }

  context.subscriptions.push(
    vscode.commands.registerCommand('stateprove.verifyXState', verifyXState),
    vscode.commands.registerCommand('stateprove.fix', () => applyFixCommand(false)),
    vscode.commands.registerCommand('stateprove.fixAll', () => applyFixCommand(true)),

    vscode.commands.registerCommand('stateprove.verify', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || !isDppDocument(editor.document)) {
        vscode.window.showWarningMessage('Stateprove: .dpp ファイルを開いてから検証を実行してください。');
        return;
      }
      const doc = editor.document;
      const file = doc.fileName;
      const sourceText = doc.getText();
      const cwd = getCwd(file);

      output.show(true);
      output.appendLine(`[Stateprove] 形式検証を開始: ${path.basename(file)}${doc.isDirty ? ' (未保存バッファ)' : ''}`);
      updateStatusBar('running');

      const res = await vscode.window.withProgress(
        {
          location: vscode.ProgressLocation.Notification,
          title: `Stateprove: ${path.basename(file)} を形式検証中...`,
          cancellable: true,
        },
        (_progress, token) => runStateproveAsync(['--stdin', '--json'], cwd, sourceText, token, 120000)
      );

      if (res.cancelled) {
        output.appendLine('[Stateprove] 検証をキャンセルしました。');
        updateStatusBar('idle');
        return;
      }

      diagnostics.delete(doc.uri);
      try {
        const parsed = JSON.parse(res.stdout);
        // Compile error returned as diagnoseDpp payload
        if (parsed.ok === false && Array.isArray(parsed.diagnostics)) {
          await runCheckDiagnostics(doc);
          output.appendLine(`[Stateprove] 構文エラーが ${parsed.diagnostics.length} 件あります。`);
          vscode.window.showErrorMessage(`Stateprove: 構文エラーが ${parsed.diagnostics.length} 件あります。`);
          return;
        }

        output.appendLine(`[Stateprove] ${parsed.model}: ${parsed.result} (${parsed.proofMs || 0} ms)`);
        if (parsed.result === 'FAILS') {
          const analysis = buildFailureAnalysis(sourceText, parsed);
          if (Array.isArray(parsed.replay) && parsed.replay.length) {
            output.appendLine(`  反例リプレイ (${parsed.replay.length} ステップ):`);
            parsed.replay.forEach((st, idx) => {
              const op = st.op === 'dispatch'
                ? `dispatch(${st.event})`
                : st.op === 'advance'
                  ? `advance(${st.d}ms)`
                  : `${st.op}(${JSON.stringify(st.inputs || {})})`;
              output.appendLine(`    ${idx + 1}. ${op} -> ${st.code || 'OK'}`);
            });
          }
          for (const line of analysis.reportLines) {
            output.appendLine(line);
          }

          const diagRange = new vscode.Range(analysis.diagnosticLine, analysis.startCol, analysis.diagnosticLine, analysis.endCol);
          const diag = new vscode.Diagnostic(diagRange, analysis.diagnosticMessage, vscode.DiagnosticSeverity.Error);
          diag.source = 'stateprove-verify';
          diag.code = parsed.code || 'FAILS';
          diagnostics.set(doc.uri, [diag]);

          updateStatusBar('fails');
          vscode.window.showErrorMessage(`Stateprove FAILS (L${analysis.diagnosticLine + 1}): ${analysis.diagnosticMessage}`);
        } else if (parsed.result === 'PROVED' || parsed.result === 'PROVED_EXACT_REALS') {
          const ov = parsed.overflow ? parsed.overflow.result : 'N/A';
          output.appendLine(`  安全性を証明しました (${parsed.result}) / 53-bit 整数オーバーフロー: ${ov}`);
          updateStatusBar('proved', `${parsed.proofMs || 0}ms`);
          vscode.window.showInformationMessage(`Stateprove ${parsed.result}: 全ての状態遷移で不変条件が成立します (${parsed.proofMs || 0} ms, overflow: ${ov})`);
        } else {
          updateStatusBar('idle');
          vscode.window.showWarningMessage(`Stateprove: ${parsed.result}`);
        }
      } catch {
        updateStatusBar('idle');
        output.appendLine(res.stderr || res.stdout || (res.error && res.error.message) || 'Failed to run Stateprove CLI');
      }
    }),

    vscode.commands.registerCommand('stateprove.format', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || !isDppDocument(editor.document)) return;
      const res = await runStateproveAsync(['fmt', '--stdin'], getCwd(editor.document.fileName), editor.document.getText(), null, 15000);
      if (res.status === 0 && res.stdout && res.stdout !== editor.document.getText()) {
        const fullRange = new vscode.Range(
          editor.document.positionAt(0),
          editor.document.positionAt(editor.document.getText().length)
        );
        await editor.edit((eb) => eb.replace(fullRange, res.stdout));
      }
    }),

    vscode.commands.registerCommand('stateprove.previewMermaid', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || !isDppDocument(editor.document)) {
        vscode.window.showWarningMessage('Stateprove: .dpp ファイルを開いてからプレビューを実行してください。');
        return;
      }
      previewCtrl.open(editor.document);
    })
  );
}

function deactivate() {}

module.exports = {
  activate,
  xstateArgs,
  deactivate,
  findStateBlockLine,
  findInvariantLineInState,
  findTransitionLine,
  buildFailureAnalysis,
  buildPreviewHtml,
};
