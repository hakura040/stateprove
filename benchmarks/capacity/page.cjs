'use strict';
const summarize=require('./summary.cjs');
const fs=require('node:fs');
const base='https://hakura040.github.io/stateprove/';
const repo='https://github.com/hakura040/stateprove/tree/main/benchmarks/capacity';
const formats={v5:'XState v5',v6:'XState v6 β',dpp:'DPP'};
module.exports=function render(ja) {
  const data=summarize(fs.readFileSync(__dirname+'/samples.jsonl','utf8'));
  const l=(en,jp)=>ja?jp:en;
  const title=l('How large a model can I check?','どの規模まで検証できる？');
  const description=l('CLI timings and memory for XState v5, XState v6 beta and DPP. Compare proof, counterexample search and finite exploration.','XState v5・v6 ベータと DPP の実測値。証明、反例探索、有限探索でかかる時間とメモリを比較します。');
  const labels={ring:l('Safety proof','安全性の証明'),bug:l('Counterexample','反例探索'),flags:l('Finite exploration','有限探索')};
  const sizes=(type,format)=>data.filter(d=>d.family===type&&d.format===format).sort((a,b)=>a.n-b.n);
  function limit(type,format,budget) {
    const list=sizes(type,format);
    if (!list.length) return '—';
    let n;
    for(const d of list) {
      if (!d.ok||d.max>budget) break;
      n=d.n;
    }
    return n===undefined?'—':(type==='flags'?2**n:n).toLocaleString('en-US');
  }
  function table(head,rows) {
    return '<div class="scroll" tabindex="0"><table><thead><tr>'+head.map(x=>'<th scope="col">'+x+'</th>').join('')+
      '</tr></thead><tbody>'+rows.map(row=>'<tr>'+row.map((v,i)=>i?'<td>'+v+'</td>':'<th scope="row">'+v+'</th>').join('')+'</tr>').join('\n')+'</tbody></table></div>';
  }
  function budgets() {
    const rows=[];
    for (const type of Object.keys(labels)) for (const [key,name] of Object.entries(formats)) {
      if(!sizes(type,key).length) continue;
      rows.push([labels[type],name,...[1000,5000,10000].map(b=>limit(type,key,b))]);
    }
    return table([l('Task','検査'),l('Input','入力'),'1 s','5 s','10 s'],rows);
  }
  function details(type) {
    const rows=data.filter(d=>d.family===type).sort((a,b)=>a.n-b.n||a.format.localeCompare(b.format))
      .map(d=>[type==='flags'?d.n+' / '+(2**d.n).toLocaleString('en-US'):d.n,formats[d.format],
        d.ok?'<code>'+d.outcome+'</code>':'<b>'+d.outcome+'</b>',d.median,d.max,d.peak??'—']);
    return table([type==='flags'?l('Bits / possible','ビット / 組合せ'):l('States','状態数'),l('Input','入力'),l('Outcome','結果'),l('Median ms','中央値 ms'),l('Max ms','最大 ms'),'RSS MiB'],rows);
  }
  return `<!doctype html>
<html lang="${l('en','ja')}"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${title} · Stateprove</title><meta name="description" content="${description}">
<link rel="canonical" href="${base}${l('capacity.html','capacity-ja.html')}">
<link rel="alternate" hreflang="en" href="${base}capacity.html">
<link rel="alternate" hreflang="ja" href="${base}capacity-ja.html">
<link rel="stylesheet" href="style.css">
<style>
h1{max-width:22ch;font-size:clamp(2rem,5vw,4rem)}
p{max-width:75ch}.scroll{overflow-x:auto}table{border-collapse:collapse;width:100%;font-size:1rem;font-variant-numeric:tabular-nums}
th,td{padding:.6rem;text-align:right;white-space:nowrap;border-bottom:1px solid #354761}th:first-child{text-align:left}
tbody tr:hover{background:#213657}summary{cursor:pointer;color:#afffcf;padding:1em 0}
</style></head><body>
<nav><strong><a href="${l('index.html','ja.html')}">Stateprove</a></strong><a href="${l('capacity-ja.html','capacity.html')}">${l('日本語','English')}</a><a href="${repo}">GitHub</a></nav>
<main><h1>${title}</h1><p>${description}</p>
<p>Stateprove 0.2.2 · Node 24.22.3 · XState 5.33.5 / 6.0.0-beta.12 · TypeScript 5.9.3</p>
<p>${l('For a 5 s check, all three inputs proved the 128-state ring in every trial. At 256 states only DPP met that budget consistently. A 512-step violation was easier to find than proving safety for the same size.', '5秒を目安にすると、128状態の輪は全形式で毎回証明できました。256状態で毎回5秒以内だったのは DPP です。512状態ではどの形式も安全性の証明を完了できませんでしたが、512手の反例は全形式で見つかりました。')}</p>
<section><h2>${l('Largest tested size within each time budget','時間内に完了した測定規模')}</h2>
<p>${l('Read the first two tasks in control states and the last in reachable snapshots. An example with 14 bits has 16,384 snapshots even with one control state. Each cell requires three correct runs within budget at this size and every smaller size tested. A dash means no qualifying sample. These are planning examples, not engine limits.','証明と反例探索は図の状態数、有限探索は到達スナップショット数です。例えば図の状態が1つでも、14ビットなら16,384通りです。測った小さい規模から連続して3回すべて正しい判定で時間内に収まった最大値を示します。該当なしは「—」。製品の上限ではありません。')}</p>
${budgets()}</section>
<h2>${l('Proof and counterexample search','証明と反例探索')}</h2>
<p>${l('N states form a ring. One NEXT edge per state writes the next index to a single integer. The invariant requires x ≥ 0. The buggy last edge writes −1. Each FAILS trace must contain exactly N steps. Inputs are v5 JSON, v6 TypeScript and DPP. The v6 front end requests a 5 s solver budget. The proof pipeline may find bugs by concrete search.','N個の状態を輪にして、各状態から NEXT で次の番号を整数変数に書きます。不変条件は x ≥ 0。バグ版は最後の遷移で −1 を書きます。反例は必ず N 手か検査します。入力は v5 JSON、v6 TypeScript、DPP。v6 はソルバーに5秒の予算を要求します。証明コマンド内で具体探索により反例が見つかる場合もあります。')}</p>
${['ring','bug'].map(k=>'<details><summary>'+labels[k]+'</summary>'+details(k)+'</details>').join('')}
<h2>${labels.flags}</h2>
<p>${l('A single control state toggles one independent bit per event. With b bits there are 2ᵇ snapshots and b × 2ᵇ transitions. EXHAUSTED requires both counts to match. Both runtimes use maxStates 32,768. The 16-bit sample deliberately exceeds it. v5 also has a 5 s internal limit, v6 a depth limit of 100. DPP is excluded from this runtime comparison.','図は1状態。イベントごとに独立した1ビットを反転します。b ビットで 2ᵇ 通り、遷移は b × 2ᵇ 本。EXHAUSTED は両方の件数も照合します。両版の maxStates を32,768に設定し、16ビットでは意図的に超えます。v5 は内部5秒、v6 は深さ100の制限もあります。XState ランタイムの比較なので DPP は対象外です。')}</p>
${details('flags')}
<h2>${l('How to interpret the measurements','読み方と再現条件')}</h2>
<p>${l('Linux, AMD EPYC 9V74, 2 CPU quota, 8 GiB. Three separate CLI processes per case, one at a time. Wall time includes Node startup, loading, checking and JSON output. It excludes model generation. RSS is the largest main-process peak across trials. Missing readings are marked —.','Linux、AMD EPYC 9V74、CPU 割当2、メモリ8 GiB。毎回別プロセスで各条件を3回順番に実行。Node 起動・読み込み・検証・JSON 出力を含み、入力生成は除外。RSS は CLI 親プロセスのピークの3回中最大値です。欠測は「—」です。')}</p>
<p>${l('TIMEOUT is an external 10 s cutoff. UNKNOWN is inconclusive. Timings for either are time spent, not time to a solution. Branching, guards, history, timers and concurrent actors can change the result substantially. Benchmark your own models before setting CI limits.','TIMEOUT は外部から10秒で停止。UNKNOWN は未判定。いずれも所要時間は停止までの時間です。分岐、ガード、履歴、タイマー、並行アクターで結果は大きく変わります。CI の制限は自分のモデルでも測って決めてください。')}</p>
<a href="${repo}">${l('Reproduce the runs','再現手順')}</a> · <a href="${repo.replace('/tree/','/blob/')}/samples.jsonl">${l('Raw samples','全測定データ')}</a>
</main></body></html>\n`;
};
