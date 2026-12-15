# XState v6 の TypeScript 遷移関数を証明する（実験版）

[ガイド一覧](index.md)

CLI は `.ts` と `init` が作る `.ts.txt` に対応します。`ts --help` と `ts model.ts --json` が使えます。compare はモデルと不変条件の識別情報で変更を検出します。意味が同じ書き換えも含めて人が確認します。 [CLI](cli.md)

[English](typescript-v6.en.md) · **日本語**

対象は Node.js、TypeScript 5.9.3、xstate-v6（xstate 6.0.0-beta.12 の別名）。このリポジトリで実行する。既存の v5 向け verify コマンドは変更していない。

```sh
npm ci
npm run check:ts
node packages/cli/bin/stateprove.cjs ts examples/ts/stock.ts
node packages/cli/bin/stateprove.cjs ts examples/ts/stock-bug.ts
```

最後のコマンドは意図的に終了コード1になる。CLI の ts は入力を読み取って解析する。対象を import せず、実 Actor も起動しない。型検査は別途 tsc で行う。check:ts は同梱の2例を strict で型検査してから、信頼済みサンプルを実行する。

## 仕様と修正

[修正前](../examples/ts/stock-bug.ts) の TAKE は残数がゼロでも引き当てる。初期値3から4回で −1 になり、末尾の invariant に違反する。[修正後](../examples/ts/stock.ts) では条件を context.units > 0 とした。入力は宣言したすべてのイベントの任意の有限列。未処理のイベントでは状態を維持する。初期状態とイベント後の状態ごとに検査する。

|終了コード|result|意味|
|---|---|---|
|0|PROVED|生成した整数モデルで到達可能な全状態の不変条件と演算の安全整数範囲を証明|
|1|FAILS|不変条件違反または演算途中も含む安全整数範囲外。replay は IR 上の操作列|
|2|UNKNOWN|未対応構文、時間不足、数値安全性未証明など。成功として扱わない|

CLI は JSON を標準出力に返す。未対応構文の位置は line と column（1始まり）を参照。外部プロジェクトで API を使う場合は @stateprove/xstate と TypeScript 5.9 系を同じ環境に入れる。未公開の変更はリポジトリのワークスペースで試す。

## 入力の範囲

- 冒頭は `import { createMachine } from 'xstate-v6';`。次に export const machine と export const invariant をこの順で宣言する。名前付き補助関数や追加のトップレベル文は不可。型注釈は静的な証明の仮定に使わない。
- id（任意）、initial、context、states を持つ平坦なマシン。名前は英字開始、以降は英数字と下線。Object.prototype と衝突する名前は不可。初期値は10進の安全整数。負のゼロは整数0と同一視する。文字列・浮動小数・オブジェクト同一性・ビット演算は扱わない。
- 状態ごとの on に引数が ({ context }) の同期アロー関数を置く。戻り値は静的な target と全フィールドの context のいずれか、または両方を持つオブジェクト。更新を省くときは context 自体を省く。複数の更新はすべて遷移前の値を読む。イベントのデータ、階層、並行 Actor、タイマー、invoke、I/O は対象外。
- 関数先頭の const、if / else、return、三項式、加減算、整数比較（=== と !== を含む）、真偽値の &&、||、! を扱う。関数ごとに128経路、全体で1000 SSA 演算、各式の展開は1024ノードまで。任意の TS を型検査する機能ではない。実際に v6 で動作するモデルを入力する。

## ライブラリと再生

```js
const api = require('@stateprove/xstate/typescript.cjs');
const source = require('node:fs').readFileSync('examples/ts/stock-bug.ts', 'utf8');
const result = api.prove(source, { timeoutMs: 5000 });
if (result.result === 'FAILS') {
  console.log(api.replayTrusted(source, require('xstate-v6'), result));
}
```

**replayTrusted は入力を JavaScript に変換して現在の権限で実行する。信頼済みのソース限定。** 新しい Actor で違反前の状態と変数を IR と照合し、最後に違反を観測する。途中だけのオーバーフローが最終状態に残らなければ NOT_OBSERVABLE_ON_ACTOR。JavaScript が例外を投げるという主張ではない。

compile は TransitionSystemIR を生成する。proveMath は共通エンジンの低レベル結果であり、数学的な不変条件が成立しても数値安全性は未証明の場合がある。CI には prove または ts を使う。短い反例は具体探索を優先し、証明は既存の IC3ia を利用する。timeoutMs は探索の予算であり、パースを含むプロセスの実時間上限ではない。

## 比較デモ

`npm run demo:ts` で [比較コード](../benchmarks/v6-typescript.cjs) を実行する。v6 の直接探索は深さ100・最大1000状態で非負性を検査する。TS 版はさらに全演算の安全整数範囲も要求する。両方式で検査項目が異なる点に注意。

|入力|v6 直接探索|TS 版|
|---|---|---|
|在庫3、修正済み|EXHAUSTED（4状態）|PROVED|
|在庫3、境界条件の誤り|FAILS|FAILS、4手目に Actor で −1|
|在庫100万、修正済み|UNKNOWN（101状態）|PROVED|
|2⁵³−1 に1を加算|EXHAUSTED（2状態）|FAILS、1手目に Actor で 2⁵³|
|除算|UNKNOWN（深さ上限）|UNKNOWN（構文未対応）|

安全整数の例では 2⁵³ にさらに1を足しても JavaScript の丸めで変化しないため、非負性だけなら探索は閉じる。比較は用途の違いを示すもので、速度の優劣を一般化できない。時間の出力は単発計測で、直接探索の初期トランスパイルと TS 版の反例再生を含まない。

check:ts はさらに [Actor と IR の差分検査](../benchmarks/v6-typescript-differential.cjs) を実行する。初期値5種 × 比較演算子6種 × 引き当て数3種の90例について最大10手、正常時の在庫数と最初の不変条件違反の有無を比較する。対応構文全体についての等価性証明ではない。
