'use strict';

function escape(value) {
  const text = typeof value === 'string' ? value : JSON.stringify(value, null, 2);
  return String(text).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
}

function renderCoverage(report,t) {
  if (!report) return '';
  const titles = { states: t('状態','States'), transitions: t('選択された分岐','Selected branches'), guards: t('評価したガード','Evaluated guards'),
    events: t('受理可能な入力種別','Accepted event types'), properties: t('判定した条件','Evaluated properties') };
  const status = { reached: t('到達','Reached'), unobserved: t('未確認','Unobserved'), unreached: t('範囲内で未到達','Unreached within bounds'), violation: t('違反','Violation') };
  const rows = Object.entries(report.metrics).map(([k,m]) =>
    `<tr><th>${titles[k]}</th><td>${m.hit} / ${m.total}</td><td>${m.total ?
      '<progress max="100" value="' + m.percent + '"></progress> ' + m.percent + '%' : t('対象なし','Not applicable')}</td></tr>`);
  const badge = n => `<span class="node ${n.status}">${escape(n.id)} · ${status[n.status]}</span>`;
  const byId = new Map(report.nodes.map(n => [n.id,n]));
  const label = id => byId.has(id) ? badge(byId.get(id)) : escape(id);
  const links = report.branches.map(b =>
    `<li>${label(b.source)} <b>${escape(b.type)} #${b.index}</b> → ${b.destinations.map(label).join(', ')}
    <small>${b.selected ? t('選択済み','Selected') : t('未選択','Not selected')}</small></li>`);
  return `<h2>${t('探索カバレッジ','Exploration coverage')}</h2><table>${rows.join('')}</table>
    <p>${t('対象は明示的な外部イベント分岐です。判定数には違反も含みます。','Coverage includes explicit external event branches. Evaluations include violations.')}</p>
    <div>${report.nodes.map(badge).join('')}</div>
    <details><summary>${t('状態遷移と分岐','States and branches')}</summary><ul>${links.join('')}</ul></details>`;
}

function renderTrace(result,lang='ja') {
  const t = (ja,en) => lang==='en' ? en : ja;
  const path = result.trace || result.witness || [];
  let elapsed = 0;
  const rows = path.map((step, i) => {
    elapsed += step.advanceMs || 0;
    const event = step.event?.type ?? (i ? '+' + step.advanceMs + ' ms' : t('初期状態','Initial state'));
    const loop = i === result.cycleStart;
    const details = { changes: result.analysis?.steps[i - 1]?.changes, event: step.event, context: step.context, output: step.output,
      fired: step.fired, children: step.children, messages: step.messages, history: step.history };
    return `<li class="${loop ? 'loop' : ''}" id="step-${i}">
      <details ${i === path.length - 1 ? 'open' : ''}>
      <summary><small>#${i} · ${elapsed} ms</small> ${escape(event)} → <b>${escape(step.value)}</b>
      ${loop ? ' ↻ ' + t('循環開始','Loop starts') : ''}</summary><pre>${escape(details)}</pre></details></li>`;
  });
  const back = Number.isInteger(result.cycleStart)
    ? '<a href="#step-' + result.cycleStart + '">↻ ' + t('循環開始へ戻る','Back to loop start') + '</a>' : '';
  return `<!doctype html><html lang="${lang==='en'?'en':'ja'}"><meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <meta http-equiv="Content-Security-Policy" content="default-src 'none';style-src 'unsafe-inline'">
  <title>Stateprove · ${escape(result.code)}</title>
  <style>
  body{margin:auto;max-width:850px;padding:4vw;color:#182d41;background:#f3f6f9;font:16px/1.65 system-ui}
  h1{font-size:clamp(18px,4vw,30px);overflow-wrap:anywhere}small,a,b{color:#006965}
  ol{list-style:none;border-left:3px solid #97b9bc;padding-left:18px}
  li{margin:12px 0;background:white;padding:14px;border-radius:10px;overflow-wrap:anywhere}
  .loop{outline:2px solid #c47823}summary{cursor:pointer}pre{overflow:auto;background:#142d43;color:#dcf5fb;padding:14px;border-radius:6px}
  table{width:100%;background:white;border-radius:10px}td,th{text-align:left;padding:6px}
  progress{accent-color:#006965;width:45%}.node{display:inline-block;padding:4px 9px;margin:3px;border-radius:6px;overflow-wrap:anywhere}
  .reached{background:#c6f2e2}.unreached{background:#dde4eb}.unobserved{background:#ffe6ac}.violation{background:#ffcaca;color:#801a27}
  </style><main><b>STATEPROVE / ${escape(result.result)}</b>
  <h1>${escape(result.code)}</h1><p>${result.states} ${t("状態","states")} · ${result.transitions} ${t("遷移","transitions")}</p>
  ${result.asyncModel ? `<h2>${t('非同期モデルの仮定','Async model assumptions')}</h2><pre>${escape({ ...result.asyncModel, modeledVerdict: result.modeledVerdict })}</pre>` : ""}
  ${renderCoverage(result.coverage?.report,t)}
  ${result.reduction ? '<p>' + t('反例の短縮','Trace reduction') + ' ' + escape(result.reduction.before) + ' → ' + escape(result.reduction.after) + ' ' + t('遷移','transitions') + '</p>' : ''}
  ${result.analysis?.lastTransition ? '<h2>' + t('違反直前の遷移','Transition before violation') + '</h2><pre>' + escape(result.analysis.lastTransition) + '</pre>' : ''}
  ${result.warnings?.length ? '<h2>' + t('警告','Warnings') + '</h2><pre>' + escape(result.warnings) + '</pre>' : ''}
  <details><summary>${t('検証範囲','Verification scope')}</summary><pre>${escape(result.coverage)}</pre></details>
  ${result.message ? '<pre>' + escape(require('./display-message.cjs')(result.message,lang)) + '</pre>' : ''}
  ${result.reports ? result.reports.map(r => '<details><summary>' + escape(r.file) + ' · ' + escape(r.result) + '</summary><pre>' + escape(r) + '</pre></details>').join('') : ''}
  ${result.inferred ? '<details><summary>' + t('推定したイベントと型','Inferred events and types') + '</summary><pre>' + escape(result.inferred) + '</pre></details>' : ''}
  ${result.checks ? '<h2>' + t('検査結果','Checks') + '</h2><pre>' + escape(result.checks) + '</pre>' : ''}
  <h2>${result.trace ? t('反例','Counterexample') : result.witness ? t('到達経路','Witness') : t('経路なし','No path')}</h2>
  <ol>${rows.join('')}</ol>${back}</main></html>`;
}
module.exports = { renderTrace };
