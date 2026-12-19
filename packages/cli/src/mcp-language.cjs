'use strict';
const display = require('./display-message.cjs');

const descriptions = {
  review_xstate_repair:'v5 JSON または v6 TypeScript の修正案を静的に検証し、元の反例を修正後の内部モデルで再生します。',
  prove_xstate_v6:'対応する XState v6 の TypeScript を実行せずに記号検証します。machine と invariant をエクスポートしてください。',
  check_xstate:'登録済みモデルを CLI と同じ方式で検証します。CJS は有限探索、JSON と TypeScript は記号証明です。実行に副作用が伴う場合があります。',
  review_dpp:'DPP をファイルに書き込まずにレビューします。source を省くと雛形を返します。修正案を確認して再送してください。',
  check_dpp:'DPP 1.0 の構文と型を検査し、診断、候補、修正案を返します。',
  fix_dpp:'セミコロン、論理演算子、パス等の修正案と修正後の DPP を返します。',
  prove_dpp:'JavaScript の IC3ia と SMT ソルバーで DPP モデルを検証します。',
  prove_xstate:'XState v5 の JSON 設定を検証します。',
  generate_lean:'DPP から V53 の初期化、遷移、不変条件を表す Lean 4 コードを生成します。',
  certify_lean:'IC3ia で DPP を検証し Lean 4 証明書を生成します。'
};
const fields = {
  original:'修正前の v5 設定または v6 ソース',candidate:'同じ形式の修正案',eventParameters:'イベントごとの必須の安全な整数フィールド',
  typescript:'xstate-v6 から createMachine を読み込む TypeScript ソース',
  modelId:'サーバーに登録したモデル ID（パス不可）',
  actor:'許可済みのモデルで反例を実アクター再生する（既定 false）',
  source:'DPP のソースコード', all:'誤字の推定修正も含める（既定 false）',
  timeoutMs:'時間上限（1〜30000 ミリ秒、既定 30000）', property:'追加検査する不変条件の式',
  emitNodeTest:'モデルの反例を確認した場合に node:test を含める（追加条件なしの場合のみ）',
  config:'XState v5 のマシン設定', name:'Lean 4 名前空間またはモジュール名',
  abstractEffects:'未対応のアクションや副作用を抽象遷移として扱う（既定 false）',
  verify:'STATEPROVE_MCP_ALLOW_LEAN=1 の場合にローカルの lean コマンドで証明書を検査する（既定 false）'
};
function toolsFor(tools,lang) {
  if (lang!=='ja') return tools;
  const copy=structuredClone(tools);
  for (const tool of copy) {
    tool.description=descriptions[tool.name];
    for (const [key,schema] of Object.entries(tool.inputSchema.properties)) {
      schema.description=['prove_xstate_v6','review_xstate_repair'].includes(tool.name) && key==='timeoutMs' ? '時間上限（1〜30000 ミリ秒、既定 5000）' : tool.name==='review_dpp' && key==='timeoutMs'
        ? '時間上限（1〜30000 ミリ秒、既定 3000）' : fields[key];
    }
  }
  return copy;
}

const guidance = {
  EDIT_SPEC:['Replace the starter assumptions and define what a repeated event should do.','雛形の前提を置き換え、イベント再送時の動作を定義してください。'],
  REVIEW_EDITS:['Review the proposed edits and submit the revised source.','修正案を確認し、変更した仕様を再送してください。'],
  REVIEW_TRACE:['Inspect the failing operation and the preceding state.','違反した操作と直前の状態を確認してください。'],
  REVIEW_ASSUMPTIONS:['Check that the proved model matches the intended environment.','証明したモデルと実際の環境の前提を照合してください。'],
  INVESTIGATE:['Some checks remain unresolved. Review the proof and certificate.','未確定の検査があります。証明結果と証明書を確認してください。']
};
function contentFor(data,lang) {
  const content=[{type:'text',text:JSON.stringify(data,null,2)}];
  if (!lang) return content;
  const lines=[];
  if (data.next && Object.hasOwn(guidance,data.next)) lines.push(guidance[data.next][lang==='ja'?1:0]);
  for (const d of data.diagnostics || data.remaining || []) {
    lines.push([d.code,display(d.message,lang),display(d.fix,lang)].filter(Boolean).join(' · '));
  }
  for (const edit of data.applied || []) lines.push(display(edit.why,lang));
  const proof=data.proof || data;
  if (proof.message) lines.push(display(proof.message,lang));
  if (data.explanation?.suggestion) lines.push(display(data.explanation.suggestion,lang));
  if (lines.length) content.push({type:'text',text:lines.join('\n')});
  return content;
}
module.exports={contentFor,toolsFor};
