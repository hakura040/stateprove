# Promise・タイマー・アクターの探索

[English](xstate-async.en.md) · [ガイド一覧](index.md) · [導入](../README.ja.md#初めての導入) · [保証範囲](compatibility.md)

## Promise の成功・失敗・キャンセルを探索する

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-request.json
```

信頼できるファイルで次のコマンドを実行すると、検査条件の候補を JSON で確認できます。

```sh
node packages/cli/bin/stateprove.cjs infer-async examples/request-auto.ts > proposal.json
node packages/cli/bin/stateprove.cjs verify examples/request-auto.ts
```

`inferAsyncModel(machine)` は名前付きの起動を Promise と仮定し、成功値 null、エラー、未完了を提案します。
CJS の入力はイベント名のみです。数値の after から時間刻みを推定します。
`exploreAsync(machine)` と TS の `verify` は推定が残ると `UNKNOWN` を返し、仮定下の結果を
`modeledVerdict` に分けます。子マシンや動的な遅延などは `unresolved` を確認してください。
実際の応答値、入力、時間刻みを確認・編集した後、`proposal.json` 内の `options` だけを
別ファイルに保存し、`--explore` に渡してください。明示した範囲だけを検査します。
読み込み時のトップレベルコードやガードは実行されます。

名前付きの `src` とマシン内で一意の `invoke.id`（省略時は XState の生成 ID）を使い、各 ID に対して
`invokeOutcomes: { request: [{ output: 42 }, { error: "offline" }] }`
のように結果の候補を指定します。各起動につき最大1回、成功または失敗が発生します。
状態を抜けると未完了の処理はキャンセルされ、再入時には同じ ID でも新しく開始します。
この例では 200 ms のタイムアウト後に RETRY を繰り返せるため、終了性検査は
`NON_TERMINATING_CYCLE` を返します。

探索と `replayOnActor` はサービスを実行せず、親マシンに結果イベントを渡します。
保存したトレースを `replayExploration` で再生する際も同じ `invokeOutcomes` を渡してください。
結果は指定した候補と時間刻みに限定されます。実サービスの応答内容や
子アクター内部の状態は検証しません。`onSnapshot` と `systemId` は未対応です。

### 入れ子の context と終了出力

`{ cart: { items: [{ id: 1 }], coupon: null } }` のような値を構造で比較します。
オブジェクトの参照同一性に依存せず、更新時には新しい値を返してください。
循環参照、同じツリー内で共有されたオブジェクト、穴のある配列、Date、Map、
アクセサ、プロパティ値の undefined は UNKNOWN になります。終了出力自体の省略は可能です。

### 応答時間とタイムアウトの競合

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-request.cjs --explore examples/xstate-delay.json
```

`timeStepMs: 10` と `invokeDelayMs: { request: 190 }` を指定すると、起動から
190 ms 後に成功または失敗の候補を処理します。例のタイムアウトは 200 ms です。
応答を 200 ms または 210 ms に変えると、タイムアウトで処理がキャンセルされ、
成功状態には到達できません。再試行時は起動時点から計り直します。

同時刻には仮想時計の `after`、期限の来た応答、外部入力の順で処理します。
同時に期限を迎えた応答同士は両方の順序を探索します。これは離散時間モデルの規則で、
実環境のイベントループの順序を保証するものではありません。

範囲指定は `invokeDelayMs: { request: { min: 180, max: 210 } }` のように書きます。
`timeStepMs: 10` の場合、180・190・200・210 ms が候補です。キャンセルされなければ
上限までに応答します。200 ms でタイムアウトする例では、成功・失敗・タイムアウトを
それぞれ探索できます。サンプルは `examples/xstate-window.json` です。

固定時間と両端は `timeStepMs` の正の整数倍で指定します。同じ ID に `{ never: true }`
を併用すると `UNKNOWN` になります。時間を指定しない ID は従来どおり任意の時点で
応答できます。再生には探索時と同じ時間設定と結果候補を渡してください。

### 応答が来ない場合の検証

```js
const result = exploreXState(machine, {
  events: [{ type: 'CANCEL' }],
  invokeOutcomes: { request: [{ output: 42 }, { never: true }] },
  checkTermination: true,
  replayOnActor: true,
});
```

`{ never: true }` を候補に加えると、その Promise が応答しない可能性も調べます。
これだけを指定すると成功・失敗イベントは発生しません。省略時の動作は従来通りです。

- `checkTermination` はタイマーがなく、保留中の全処理が無応答になり得る場合に
  `FAILS / INVOCATION_STALLED` を返します。外部からの CANCEL は必ず届くとは限りません。
- `checkDeadlock` 単独では、受け付け可能な外部イベントがある間は停止と判定しません。
- `stalledInvocations` に待機中の ID、`trace` にその状態までの経路が入ります。
  Actor 再生で確認できるのは待機状態への到達までです。無限の待ち時間は再生しません。

## after と再試行を検査する

```bash
node packages/cli/bin/stateprove.cjs examples/xstate-timeout.cjs --explore examples/xstate-timeout.json
```

この例では 300 ms で expired に到達できます。一方、200 ms ごとに RETRY で再入場するとタイマーが再設定され、待機を続けられます。終了性違反を示す NON_TERMINATING_CYCLE が返り、終了コードは 1 です。

- timeStepMs は時間の刻み幅です。指定すると各探索点で外部イベントと時間進行を選べます。外部イベントは時間を消費せず、時刻境界では満期のタイマーを登録順に処理してから外部入力を受け付けます。同時発火の途中では不変条件を評価しません。判定範囲はこの離散時間モデルです。
- 遅延は正の安全整数で刻み幅の倍数に限ります。範囲外の遅延は UNKNOWN になります。events を空配列にするとタイマーだけを対象に次の満期まで進みます。
- trace と witness の時間進行には advanceMs と発火したタイマーの ID 一覧 fired が入ります。replayOnActor を有効にすると各経路を実機と SimulatedClock で再生し、replays に状態・変数・経過時間を記録します。状態、変数、実行ステータスの不一致は UNKNOWN / REPLAY_MISMATCH になります。再生時は実際のアクションが実行されます。
- API から保存済み経路を確認するには replayExploration(machine, result.trace, { input }) を使います。照合対象は各操作後のスナップショットです。

## 静的検証の互換性変更

外部変数を読むガード、動的な初期 context、トップレベル final とルート遷移の併用などは NOT_SUPPORTED です。abstractEffects を有効にすると全体判定は UNKNOWN になり、抽象化したモデルの結果は abstractResult に入ります。実機再生を指定して違反が一致しない場合は UNKNOWN / REPLAY_MISMATCH を返します。Playground の抽象化取り込みは明示的に選択してください。

## 活性と弱公平性

`exploreXState` と CLI の `--explore` で次のプロパティを指定できます。

```json
{
  "events": [{"type":"RETRY"}],
  "timeStepMs": 10,
  "liveness": {"from":"error", "to":"ready", "withinMs":3000, "weakFairness":["RETRY","$time"]},
  "replayOnActor": true
}
```

`from` に入るたびに、全経路で `to` への復帰を要求します。最古の未達要求を保持し、
`from` を省略すると初期状態から一度の到達を要求します。未到達の起点では条件は自明に成立します。
`withinMs` は任意で、仮想時計の経過時間だけを数え、期限ちょうどの到達を許します。
安定状態と有効な遷移からなる最大経路を検査し、停止・期限超過・未達の循環を区別します。
`weakFairness` は無限経路で継続して有効な指定イベント種別（`$time` は時計の進行）が
永久に無視されないという仮定です。断続的な有効化や同一種別のペイロード間の公平性は保証しません。
`checkTermination` は独立して全循環を検査します。反例の `cycleStart` は繰り返しの始点です。

## 同期 Actor システムの探索

```sh
node packages/cli/bin/stateprove.cjs examples/xstate-actors.cjs --explore examples/xstate-actors.json --actor-system
```

`exploreActorSystem(machine, options)` は経路ごとに実際の Actor を起動し直します。
**信頼できる副作用のないマシンだけ**を使用してください。アクションは繰り返し実行されます。
親への外部イベントから、子マシンの invoke、spawnChild、stopChild、sendTo、sendParent、
onSnapshot、onDone を XState の同期配送順で処理します。各ステップの `messages` に配送順、
`children` に子の状態を記録します。キュー処理後に `target`、`invariant`、
`checkDeadlock`（親が受理できる外部入力がない非終了状態）を検査します。

安定した ID と決定的な状態遷移を使い、Actor 参照を context に保存しないでください。
任意の配送順、非同期サービス、タイマー、活性は対象外です。メッセージと内部遷移の
合計が1ステップの `maxMessages`（既定1000）を超えると UNKNOWN になります。

## 入力待ちと反例照合

応答期限の計測中は、マシンにタイマーがなくても時間が進みます。外部入力は任意です。
`minEventDelayMs` は起動時および外部入力後に次の入力まで待つ最短時間です。
`waitForInput: true` は期限外でも無入力のまま時間を進める経路を追加します。
どちらも `timeStepMs` を指定します。時間経過を優先する仮定には弱公平性の
`$time` を使用します。`zeroTimeCycle` は返された循環で時計が進まない場合に true です。

保存した反例は `replayExploration(machine, result.trace, { ...options, expectedCode: result.code, cycleStart: result.cycleStart })`
で再確認できます。元の events と時間設定を渡すと入力候補・時間刻みも照合します。
Actor の実際のタイマー配送と記録を比較し、循環の閉路、未達要求、弱公平性を検査します。
反例のない探索完了の証明を再検査する機能ではありません。

## 非同期メッセージの有限モデル

`exploreMailboxes({ client, server }, { order: 'any', capacity: 8, delaySteps: 2, loss: true, duplicate: true, eventually: s => s.actors.client.value === 'ready' })`
は固定した XState マシン間の配送を探索します。送信アクションは XState の
`emit({ type: 'message', to: 'server', event: { type: 'REQUEST' } })` で指定します。
外部入力は `inputs: [{ to: 'client', event: { type: 'START' } }]` です。
既存の sendTo を自動変換しません。子の動的生成、実サービス、after はこの API の対象外です。

既定は宛先ごとの FIFO、遅延なし、欠落・重複なしです。delaySteps は配送可能になるまでの
論理刻みで、実時間ではありません。配送を先送りする経路も調べ、eventually は公平性を
仮定しません。重複は元のメッセージにつき最大1回で、終了済みの宛先への配送は破棄します。
全キュー合計の capacity 超過は UNKNOWN です。checkDeadlock は未終了の Actor が残り、
配送・外部入力・時計進行がすべて不可能な状態を検出します。

## 複数の時相条件をまとめて検証

```js
exploreXState(machine, {
  events: [{type:'GO'}, {type:'RETRY'}],
  properties: {
    reachable: { EF: 'ready' },
    recoverable: { AG: { EF: 'ready' } },
    response: { response: ['error', 'ready'] },
    safe: { G: s => s.context.count >= 0 }
  }
})
```

`properties` は単独で指定します。探索した1個のグラフで各式を評価し、初期状態での
結果を `checks` に返します。グラフ未完成の場合は判定保留です。終端は自己ループとして扱います。
状態名、真偽値を返す純粋な関数、not、and、or と CTL の AX/EX、AF/EF、AG/EG、
AU/EU を組み合わせられます。and/or と until は配列、until は左条件と右条件の順です。
LTL は全経路上の X、F、G、U、GF、response（常に起点からいつか応答）の部分集合で、
引数は状態述語に限ります。一般の入れ子 LTL、公平性付き CTL、式ごとの反例出力は未対応です。

単独の `liveness.strongFairness: ['GO']` は無限回有効になる GO が無限回選択される
仮定を加えます。断続的にしか有効にならない場合にも適用します。対象は外部イベント種別と
`$time` です。弱公平性との併用、および循環反例の再照合に対応します。
