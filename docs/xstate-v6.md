# XState v6 実験版　テスト後の有限探索

[ガイド一覧](index.md)

CLI では探索が遷移0件で完了すると UNKNOWN（終了2）です。初期状態のみを意図した検査には `--initial-only` を指定します。外部イベントが空でもタイマーで遷移する場合があります。ライブラリの判定とは区別してください。 [CLI](cli.md)

[English](xstate-v6.en.md) · **日本語**

検証済みの版は XState 6.0.0-beta.12。API は実験段階。v5 の依存とコマンドを維持し、開発用に別名 xstate-v6 を固定した。外部プロジェクトでは [導入手順](../README.ja.md#初めての導入) に加えて `npm install --save-exact xstate-v6@npm:xstate@6.0.0-beta.12` を実行する。v6 の機械定義とランタイムは同じパッケージから取得する。

## まず動かす

リポジトリ直下で npm ci 後に実行する。v6 コマンドは指定した CommonJS ファイルと依存を現在の権限で実行する。信頼できるコードを使い、外部への書き込みや実課金をテスト用処理に置き換える。

~~~sh
node packages/cli/bin/stateprove.cjs v6 examples/v6/payment.cjs --junit
node packages/cli/bin/stateprove.cjs v6 examples/v6/retry.cjs
node packages/cli/bin/stateprove.cjs v6 examples/v6/pending.cjs
npm run demo:v6
~~~

|例|期待する判定と読み方|
|---|---|
|[決済](../examples/v6/payment.cjs)|CONFIRM だけの有限グラフが閉じる。EXHAUSTED、終了値0|
|[リトライ](../examples/v6/retry.cjs)|RETRY 12連続で上限違反。実 Actor のスナップショットを照合し ACTOR、終了値1|
|[外部応答](../examples/v6/pending.cjs)|30 ms まで応答が届かない分岐で期限違反。モデルのみで再生し MODEL、終了値1|
|[公式テスト比較](../benchmarks/v6/README.md)|固定シードのランダムテストと両方の有限探索を比較。最後のコマンドは比較が期待通りなら0|

既定は JSON。--junit と --sarif も指定できる。CI では終了値1を再現済みの反例、2を未確定として扱う。時間上限まで違反がない BOUNDED も2。未対応、実行エラー、再生不一致、探索上限に達して未探索の状態がある場合は UNKNOWN。**EXHAUSTED は指定した入力での到達集合に限る。** 無界の算術証明、独立証明書、53-bit 検査はこのコマンドの保証に含まれない。

## API と前提

~~~js
const v6 = require('@stateprove/xstate/v6.cjs');
const { runtime, model, options, actorInvariant } = require('./examples/v6/retry.cjs');
const result = v6.explore(runtime, model, options);
if (result.result === 'FAILS') {
  console.log(v6.replay(runtime, model, options, result.trace, { actorInvariant }));
}
~~~

- 単一機械は explore が initialTransition と transition を使う。システムは exploreSystem に {root, actors, effects, mappers} を渡す。root 以外は必要に応じて指定する。CLI では後者に system: true を指定する。アダプタの機能検査は版番号の完全一致を保証しない。
- options.events は毎回送れる有限の外部イベント配列。[] なら外部送信なし。type は予約済みの xstate. 以外。input は初期入力。invariant は安定した各スナップショットを受け取り同期的に真偽値を返す。システムでは s.actors[s.root].snapshot がルートの状態。関数は純粋・決定的とし、時刻・乱数・外部可変値・オブジェクト参照の同一性に頼らない。イベントと応答は安全整数・文字列・真偽・null のプレーンなデータ木を使う。
- maxStates は既定1000、maxDepth は100。幅優先で操作数の短いものから検査する。各遷移内の無限ループには機械の options.maxIterations を設定し、CI ジョブにも時間制限を設ける。外部 JS 自体の停止は探索予算で保証できない。
- 単一機械で子 Actor、タイマー、履歴、外部効果等を扱えない場合はシステム経路を検討する。システムのキーは同じ部分木を共有するが、Actor 世代、配送番号、時刻、順序を区別する。無視される送信でも配送番号が増え続ける場合は閉包に到達せず UNKNOWN になる。
- システムの untilMs と tickMs（既定1）は絶対期限と観測刻み。全タイマーを刻みに合わせる。各時刻で時計を進める分岐と入力の分岐を探索する。期限の処理順は v6 の規則に従う。同時刻のタイマーは登録順、内部通信は FIFO。処理途中の全割り込みや連続時間は扱わない。
- responses(effect, state) は @xstate.effect に対して {kind:'resolve' または 'reject', data} の候補配列を返す。非同期処理の応答候補として使い、外部 I/O は実行しない。時計を進める分岐により無応答も表現する。期限までの無応答と永久待機は別の性質。
- deliveries には初期スナップショットから得た {address, incarnation, event} を指定できる。それぞれ最大1回送れる。世代が変わった後の誤配送は行わない。内部送信の並べ替え、任意の途中生成先は対象外。[2台の子への例](../tests/v6.test.cjs) を参照。
- API の FAILS は候補。replay の confirmed を確認する。システムなら {system:true} を渡す。CLI は JSON 往復後に自動照合する。実機照合には actorInvariant を指定する。実 Actor を起動し、各手の値・context・status と指定した述語を確認する。子 Actor の再生では宛先・世代・状態を照合する。外部応答にはモデル再生を使う。MODEL の成功は実サービスでの発生を保証しない。

## 時間論理・永久待機・配送縮約

`npm run demo:v6:temporal` で [出荷・決済・倉庫の検査](../examples/v6/temporal.cjs) を実行できる。以下は Node の `require('@stateprove/xstate/v6.cjs')` が返す API。v6 CLI は従来の不変条件用。時間論理の CI ではサンプルのように期待する判定を assert し、UNKNOWN でも失敗させる。

### 出荷できることと、必ず出荷されること

```js
const reachable = v.ctl(x, order, input, ['AG', ['EF', shipped]]);
const progress = v.ltl(x, order, input, ['F', shipped]);
```

どの状態からも出荷できるため前者は HOLDS。POLL を繰り返せるため後者は FAILS。入力は有限の events 配列。通常は単一マシン、system:true なら {root} を渡し、述語はシステム全体を受け取る。入力を受け流す遷移も辺に含め、辺のない終端には stutter 自己ループを補う。時間上限、状態数や深さによる打ち切り、非対応のデータは UNKNOWN。HOLDS はこの閉じたモデルについての判定。外部変数、オブジェクト同一性、実時間に依存する関数は使わない。

- CTL は真偽値を返す関数を原子命題とし、配列の先頭に演算子を置く。単項は not・AX・EX・AF・EF・AG・EG、二項は and・or・AU・EU。U は強い until。CTL は判定のみ。
- LTL は全経路の G p、F p、GF p、FG p、['response', p, q] の5パターン。最後は G(p → F q) で同時成立も含む。p と q は状態述語。任意の入れ子には未対応。違反時は trace の後に loop を無限反復するモデル上の反例。実 Actor での無限再生は行わない。
- LTL と stall は options.fairness に {kind:'weak' または 'strong', action:({state,op,next})=>boolean} の配列を受け取る。該当する出辺があれば実行可能とみなす。弱公平性ではいつか以降常に、強公平性では無限回実行可能なら、その動作が無限回実行される経路だけを調べる。無視される入力を除きたい場合は遷移前後の状態も判定する。公平性は環境への仮定であり、実サービスが保証するかを別途確認する。公平な経路がなければ全称判定は空虚に成立する。

### 決済の応答待ち

`v.stall(x, {root}, {events:[], responses})` は時間を持たないモデルで、保留中の外部 Effect がある状態に silence 自己ループを追加する。各 Effect ID についていつか消えるかを調べる。キャンセルで消滅する場合も待機終了に含む。現実の Promise は呼ばない。タイマーや時間上限があれば UNKNOWN。30ms 以内などの期限は既存の exploreSystem を使う。

### 在庫の二重引き当て

- `v.dependencies(x, {root}, options)` は初期状態での配送ペアの可換性を返す。別の状態には流用しない。
- `v.minimize(x, model, options, trace, {system:true, maxChecks:1000})` は同じ不変条件の違反を再生できる限り1手を削除する。minimal:true はこれ以上1手を削れない意味で、大域的な最短性ではない。予算切れは minimal:false。単一マシンは system を省き、信頼できる実 Actor で確認する場合だけ actorInvariant を渡す。循環反例は対象外。

## 配送順の探索方式を選ぶ

この機能を含むソース版で、在庫確保と決済の修正済みモデルを試します。

~~~js
const v = require('@stateprove/xstate/v6.cjs');
const { order } = require('./examples/v6/stock-payment.cjs');
const { runtime, model, options } = order({ copies: 4, repair: true });
const r = v.exploreSystem(runtime, model, { ...options, strategy: 'auto' });
console.log(r.result, r.selection.method, r.states);
~~~

結果は EXHAUSTED、por-symmetry、25状態です。既定は幅優先探索です。
auto は重複配送をまとめる効果とペア検査の費用を見積もります。
異なる入力のみ、時間制約あり、必須配送、待ち行列上限ありの場合は幅優先探索を使います。
縮約の途中で打ち切ったときは初期状態から最大1回やり直します。履歴は selection.attempts に残ります。
最短の反例が必要なら幅優先探索を指定し、待ち行列の上限には maxFrontier を使います。

- 一回限りの配送では events: [] を指定します。afterDeliveries は先に送る配送の添字です。
  時間付き幅優先探索では notBeforeMs と notAfterMs で両端を含む配送時間帯を指定できます。
  requireDelivery が有効な場合、配送先の消失・世代交代・停止や期限超過は UNDELIVERABLE となります。
- reduceDeliveries は sleep set、dporDeliveries は競合する順序の優先探索を使います。
  どちらも途中の状態を検査します。symmetry: true で宛先・世代・イベントが一致する配送をまとめます。
  先行条件として参照される番号は区別します。内部 FIFO の並べ替えと時間論理の縮約は対象外です。
  同型の子の集合には[専用APIの例](../tests/v6-replicas.test.cjs)があります。
- dependencies の第4引数には先に送った配送番号の配列を渡せます。
  pairCacheHits は同じ探索内で状態全体と配送番号の組が一致し、判定を再利用した回数です。
  データは変更せず、純粋な関数を使ってください。[性能と適用範囲](../benchmarks/v6-pairs.md)

## 探索途中で生成された子に配送する

[受注の例](../examples/v6/late-recipient.cjs)では配送番号0で注文を開きます。次の `options.deliveries` の要素を `{bindAfter:0, childPath:['worker'], event:{type:'ACK'}}` とすると、配送0の処理が落ち着いた時点でルートから子IDをたどり、宛先と世代を固定します。子を再生成しても ACK は転送しません。子が見つからなければ UNKNOWN です。配送0は暗黙の先行条件です。他の先行条件や時間枠は送信時に適用します。

宛先を後から決める配送には、次の契機を1つ指定します。

- `bindAfter: 0` は配送0の処理直後に宛先を固定します。
- `bindOn: 'spawn'` は `childPath` に新しい世代が現れたときに固定します。再生成も含みます。パスを省略すると、実行時にIDが決まる子孫も対象になります。同時に複数生成された場合は UNKNOWN です。動的に生成するロジックは `model.actors` に登録します。
- `bindAtMs: 20` は20ミリ秒まで時計を進め、その時刻のタイマーを処理した後に `childPath` を確認します。`untilMs` 以内で `tickMs` の正の整数倍を指定してください。その時点で宛先が見つからなければ UNKNOWN です。

観測するのは処理が落ち着いた時点です。契機が発生しなければ `requireDelivery` でも配送義務は生じません。時間指定のない一回限りの配送では、依存関係の照会、睡眠集合による縮約、DPOR、自動選択が使えます。順序を入れ替えた後の状態と未配送の宛先・世代を比較します。自動選択では時間指定や反復入力がある場合に幅優先探索を使います。次の例では実アクターの不変条件違反を確認できます（終了1）。

```sh
node packages/cli/bin/stateprove.cjs v6 examples/v6/late-recipient.cjs --actor
```

## コンテキストの競合候補を調べる

対応する TypeScript の範囲でソースを実行せずに、ガードの読み取り、書き込み、同一状態のイベント対を調べます。制御状態の変更も競合候補です。変数が独立でも、アクターや中間状態の観測を通じて干渉する可能性があります。診断結果は探索の枝刈りに使いません。未対応の入力や1万組を超える場合は UNKNOWN です。

```js
const v = require('@stateprove/xstate/v6.cjs');
const source = require('node:fs').readFileSync('examples/ts/stock.ts', 'utf8');
const report = v.analyzeAccess(source);
if (report.result === 'ANALYZED') console.table(report.events);
else console.log(report.reason);
```

安全性探索のオプションに `accessAnalysis: report` または `accessAnalysis: source` を渡すと、不変条件が参照する変数への書き込みと制御状態の変更を優先します。解析結果を再利用すると毎回の構文解析を省けます。UNKNOWN なら元の順です。反例を早く発見できる場合がありますが、並べ替えのコストがかかります。候補は削りません。

## 並行探索の削減

- `exploreReplicas` の `staticReduction: true` で、子の状態が変わらない任意配送を省略できます。同じ遷移表を持つ独立した子の禁止状態は、集計用関数の代わりに `forbidStates: ['error']` を渡すと代表1体で検査します。台数を参照する条件では全体を保持します。通信、ガード、アクション、タイマーを含む機械はこの形式の対象外です。
- 動的配送ではスナップショット、未配送の宛先、世代を含めて、同じ探索内で比較結果を再利用します。比較用に `dynamicPairCache: false` で無効化できます。DPORは初手が多い場合に最大8件を先に検査します。先行検査だけで安全とは判定しません。
- `events: []` の一回限りの配送では `v.dporDeliveries(x, model, {...options, timedPor: true, untilMs: 10, tickMs: 1})` または `reduceDeliveries` が使えます。時計を進める操作と配送の順序は交換せず、睡眠集合は時刻ごとにリセットします。成功は指定した時間刻みと上限内の BOUNDED です。時間付きでは対称性縮約を無効化し、応答モデル・公平性・待ち行列上限は対象外です。探索予算切れは UNKNOWN です。

[測定結果と再現手順](../benchmarks/v6-concurrency.md)

## 全探索時のメモリ使用量

宛先が固定された一回限りの配送が5件以上あり、時間指定と反復入力がない
幅優先の安全性探索では、深さごとに最大512件の計算結果を再利用します。
スナップショット全体と配送番号が一致した場合に限り、未配送の集合、配送条件、
反例の履歴は個別に保持します。30件まではビットマスク、31件以上は番号の配列を
使用します。状態の重複判定と同じく、遷移と判定には副作用のない決定的な関数を
使ってください。`reuseSteps: false` で両方の最適化を無効化して比較できます。
[安全なモデルの測定結果](../benchmarks/v6-safe-frontier.md)
