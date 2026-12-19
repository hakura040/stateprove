# 研究者向けガイド

[English](research.en.md) · [定理と実装の対応](../research/lean/implementation.md)

Stateprove は、純 JavaScript の SMT ソルバ（`@stateprove/smt`）と IC3ia モデル検査器（`@stateprove/core`）を使い、遷移系の安全性を検証する実験基盤です。記号検証には `TransitionSystemIR` を、反例の再実行には `StepEngine` を使います。API 契約は [コアの型定義](../packages/core/index.d.ts) を参照してください。

## 1. 実装済みの実験・研究インターフェース

| 実験 | インターフェース / コマンド |
| --- | --- |
| 不変条件の候補を追加して再探索する（LLM-in-the-Loop） | `proveDppAsync` / `proveXStateAsync` + `ProveOptions.candidates` + `async onStuck(stuckReport, { round, candidates })` |
| 探索手法の寄与を測る（アブレーション） | `ProveOptions.ablation`（`ice` / `widening` / `interpolation` / `accel`）と `--ablation no-ice,no-widen --json-trace` |
| 他のソルバ（Z3/Spacer, nuXmv 等）と比較する | `--export-chc` と `--export-smt2`（および `--escalate-z3`） |
| 証明書を独立に検証・Lean 4 生成/発行する | `--verify-cert`, `--lean-gen`, `--emit-lean`, `--certify-lean`（`@stateprove/dpp/lean`） |

## 2. `ic3stuck` 診断レポートスキーマ（`result === 'UNKNOWN'` 時）

`UNKNOWN` 時に返却される `result.stuck` は、`packages/core/src/ic3stuck.cjs` が生成する構造化診断オブジェクトです。

```ts
interface StuckReport {
  stop: { why: string; smt?: string };
  search: {
    frames: number;          // IC3 フレーム数
    clauses: number[];       // 各フレームの学習節数
    questions: number;       // SMT 問い合わせ総数
    badStates: number;       // 観測した違反候補数
    predecessors: number;    // 展開した前状態数
    blocked: number;         // ブロック成功数
  };
  badStates: Array<{ kind: string; count: number }>;
  transitions: Array<{ name: string; predecessors: number; blocked: number }>;
  leaves: Array<{ name: string; predecessors: number; blocked: number }>;
  repeated: Array<{
    clause: string;          // 数値リテラルを '#' で一般化した反復学習節
    values: number;          // 同一形状で学習された異なる数値の個数
    some: string[];          // 具体値サンプル
    frames: number[];        // 出現フレーム番号
  }>;
  leafNumbers?: Record<string, string>;
  time: {
    byPart: Record<string, { questions: number; ms: number }>;
    slowest: Array<{ part: string; ms: number; literals: number }>;
  };
  next: string[];            // 人間・LLM 向けの次の一手提案
}
```

## 3. LLM-in-the-Loop 閉ループ再証明サンプル（非同期 `onStuck`）

```js
const { proveDppAsync } = require('@stateprove/dpp');

async function proveWithLlm(source, askLlm) {
  return proveDppAsync(source, {
    timeoutMs: 15000,
    maxOnStuckRounds: 3,
    async onStuck(stuck, { round, candidates }) {
      const prompt = [
        `IC3ia stopped at round ${round}: ${stuck.stop.why}`,
        `Repeated clauses: ${JSON.stringify(stuck.repeated)}`,
        `Hot transitions: ${JSON.stringify(stuck.transitions.slice(0, 5))}`,
        `Hints: ${stuck.next.join(' / ')}`,
        'Propose 1-5 linear invariant candidates in SMT-LIB2 syntax (e.g., "(>= v_x 0)").',
      ].join('\n');
      return await askLlm(prompt, candidates); // Promise<string[]>
    },
  });
}
```

## 4. コマンドライン実験例

```bash
# CHC（Horn 節）をエクスポートして Z3/Spacer 等と比較
node packages/cli/bin/stateprove.cjs benchmarks/smt-unsat/models/Steps.dpp --export-chc > steps.smt2

# アブレーション計測（JSONL テレメトリ出力）
node packages/cli/bin/stateprove.cjs benchmarks/smt-unsat/models/Steps.dpp --ablation no-ice --json-trace

# Lean 4 モデル生成・IC3 証明書発行
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --emit-lean --lean-out Cert.lean
```

## 5. Lean 4 証明原典・再現性パック・引用

- Lean 4 証明原典と適用条件: [research/lean/](../research/lean/)
- 標準モデルと集計スクリプト: [benchmarks/](../benchmarks/)
- 引用メタデータ: [CITATION.cff](../CITATION.cff)

```bibtex
@software{stateprove2026,
  title   = {Stateprove: Zero-Dependency Pure-JavaScript Formal Verification Engine},
  author  = {Stateprove Contributors},
  year    = {2026},
  url     = {https://github.com/hakura040/stateprove},
  license = {MIT OR Apache-2.0}
}
```

### 証明書の検査記録

`node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --verify-cert --json`
の certificateStatus は今回の証明処理が記録した結果を表示する。別途の再検査は行わない。
obligations は初期条件・帰納性・安全性、independent は各条件の独立検査をまとめる。
false があれば FAILED、全項目が true なら PASSED、それ以外は UNAVAILABLE。
verified は両方の成功と否定情報がないことを要求する。証明判定と終了コードは変更しない。

### 計測値と非同期フック

組み込みエンジンの telemetry は取得できた queries、preds 等を数値で返す。未計測のカウンターは null とし、0 と区別する。
同期版の onStuck は候補配列または void を返す。proveAsync、proveDppAsync、proveXStateAsync は Promise も受け付け、第2引数に round と candidates を渡す。maxOnStuckRounds の既定は3。型契約は `npm run check:research` で検査できる。

## binary64 の区間帰納法

この機能を含むソースツリーで、DPP の文字列を次の関数に渡します。

~~~js
const { proveDpp } = require('@stateprove/dpp');
function inspectBounds(source) {
  const result = proveDpp(source, { binary64Box: true });
  if (result.realInterval?.method === 'inductive-box') {
    console.log(result.realInterval.bounds, result.realInterval.writes);
  }
  return result;
}
~~~

対象は階層・タイマー・自動遷移のないモデルで、各イベントの遷移は同じ状態から最大1本です。
各状態の条件をすべて満たす共通の区間を求め、初期値とガード成立時の代入結果を照合します。
既定では無効です。実数上の証明と整数オーバーフローの除外後、途中の丸めも含めて検査します。
成功時は PROVED と CERTIFIED_BINARY64 を返します。実数用の証明書だけではこの追加検査を再現できません。

代入は遷移ごとに実数変数1個まで、条件は上下限の比較（以上・以下）と AND、
演算は有限な四則演算と安全な整数入力の to_real 変換に限定します。ゼロ除算や
非有限値の可能性が残る場合や未対応の式は従来の検査に戻します。
binary64 または realInterval が false なら無効です。非同期版も同じ設定です。

[27件の比較結果と再現手順](../benchmarks/binary64-intervals.md)
