# `.dpp` 言語仕様書（`language dpp 1.0` / V53 実行コア準拠）

[ガイド一覧](index.md)

[English](dpp-language.en.md) · **日本語**

`.dpp`（D+++）は、階層型ステートマシンと不変条件（`invariant`）・タイマーを簡潔に記述し、Stateprove で形式検証するための仕様記述言語です。本仕様は `@stateprove/dpp` の V53 レキサ／パーサ／実行エンジン（[v53-engine.cjs](../packages/dpp/src/v53-engine.cjs)）を対象にしています。

---

## 1. ファイル構造

1 ファイルにつき 1 モデルのみ記述できます（`import` は単一ファイル検証では未対応）。

```dpp
language dpp 1.0;

model ModelName {
  // 宣言（順不同）
}
```

- `language dpp 1.0;` は先頭に必須です（バージョンは厳密に `1.0`）。
- コメントは `// 行コメント` および `/* ブロックコメント */` を使用できます。

---

## 2. モデル宣言（順不同）

| 宣言 | 構文 | 説明 |
| --- | --- | --- |
| 列挙型 | `enum Name { MemberA; MemberB; }` | メンバー末尾はカンマではなく **セミコロン `;`**。1 つ以上必須 |
| 外部入力 | `input name: Type = Literal;` | 外部（`start` / `setInputs` / `dispatch`）から与えられる入力値。モデル内から代入不可 |
| 状態変数 | `var name: Type = Literal;` | `action` / `entry` / `exit` で代入可能な変数 |
| 定数 | `const name: Type = Expr;` | 定数式（循環参照不可） |
| イベント | `event NAME;` / `event NAME(p: Type, q: Type);` | 引数ありの場合はカンマ区切り。引数は `guard` / `action` 内で名前参照可能 |
| 初期状態 | `initial TopState;` | トップレベル状態の単純名（1 モデルに 1 つ必須） |
| 状態 | `state Name { ... }` | 階層状態または葉状態 |
| 外部遷移 | `transition Id from Source on Trigger external to TargetPath priority Prio { [guard Expr;] [action { stmt* }] }` | 状態遷移を伴う遷移（波括弧 `{}` は空でも必須、`guard` は `action` より前） |
| 内部遷移 | `transition Id from Source on Trigger internal priority Prio { [guard Expr;] [action { stmt* }] }` | 状態を変えず `action` のみ実行（`exit` / `entry` は実行されない） |

---

## 3. 状態メンバー

```dpp
state Parent {
  initial ChildA;
  timer watchdog;
  entry { /* 状態進入時の文 */ }
  exit  { /* 状態退出時の文 */ }
  invariant count >= 0;

  state ChildA { }
  state ChildB { }
}
```

- `initial <Child>;`: 子状態を持つ複合状態では必須（直接の子の単純名）。葉状態には書けません。
- `timer <name>;`: その状態が所有するタイマー。完全パスは `<StatePath>.<name>`。状態を抜けると自動キャンセルされます。
- `entry { ... }` / `exit { ... }`: 進入時（親→子順）・退出時（子→親順）に実行されるブロック。
- `invariant nonnegative: count >= 0;` のように名前を付けると、反例の診断に名前が表示されます。各状態に書ける不変条件は1つです。複数の条件は `AND` で結合します。
- `invariant <BoolExpr>;`: すべての操作完了後、アクティブな全祖先状態＋葉状態で真であることが検証されます。偽になると `INVARIANT_FALSE` 実行時エラーとなり、Stateprove の反例（`FAILS`）となります。

---

## 4. パス・ソース・トリガー・優先度

- **状態パス**: モデル名は付けず、トップレベル状態から `.` 区切りで記述します（例: `Pump.Running`, `Master.Startup.LinkCheck`）。
- **遷移元（`from <Source>`）**:
  - `*`: すべての葉状態に一致
  - `<Path>`: `<Path>` 自身とそのすべての子孫状態に一致
  - `<Path>.*`: `<Path>` の子孫状態のみに一致（`<Path>` 自身は除く）
- **トリガー（`on <Trigger>`）**:
  - `<EVENT>`: 宣言済みイベント名
  - `auto`: 操作完了後にガードが真なら自動発火する遷移
  - `timeout(<TimerPath>)`: タイマー満了遷移（例: `timeout(Drive.Starting.startDeadline)`）
- **優先度（`priority <Prio>`）**:
  - `interrupt` > `high` > `normal` > `low`
  - 複数遷移のガードが同時に真の場合、① 優先度 → ② ソースパスの深さ → ③ 完全一致（`<Path>` が `<Path>.*` より優先）で決定します。最上位が同点の場合は `TRANSITION_AMBIGUOUS` エラーとなります。

---

## 5. 文（`action` / `entry` / `exit`）

```dpp
x = x + 1;                                  // var への代入のみ（input / const 不可）
start Drive.Starting.startDeadline for 500ms; // タイマー開始
cancel Drive.Starting.startDeadline;          // タイマー停止
```

---

## 6. 型・リテラル・演算子・組み込み関数

### 型とリテラル
| 型 | リテラル例 | 備考 |
| --- | --- | --- |
| `bool` | `true`, `false` | |
| `int` | `0`, `42`, `-10` | JS 53-bit 安全整数（$\pm(2^{53}-1) = \pm 9007199254740991$）範囲外はオーバーフロー |
| `real` | `0.0`, `1.5`, `1e-3`, `PI` | `real` に `0` は不可（必ず `0.0`）。`int` との暗黙変換なし（`to_real(x)` を使用） |
| `string` | `"hello\n"` | エスケープは `\"` `\\` `\n` `\r` `\t` のみ |
| `duration` | `10us`, `500ms`, `2s`, `1min` | 内部では非負整数マイクロ秒として保持 |
| `<Enum>` | `RunMode.Manual` | `<EnumName>.<Member>` 形式 |

### 演算子（優先度の低い順）
```text
OR  |  XOR  |  AND  |  == !=  |  < <= > >=  |  + -  |  * / %  |  単項 NOT + -
```

- **論理演算子は必ず大文字英単語**（`AND`, `OR`, `XOR`, `NOT`）。`&&` `||` `!` は構文エラーです。
- 比較の連鎖（`0 <= x <= 10`）は不可（`0 <= x AND x <= 10` と分割）。
- `int` には `/` なし（`+ - * %`）、`real` には `%` なし（`+ - * /`）、`duration` は `+ -` のみ。

### 組み込み関数
- `to_real(i)`（`int` → `real`）
- `abs(x)`, `min(a, b)`, `max(a, b)`
- `floor(r)`, `ceil(r)`, `round(r)`（`real` → `int`、`round` は 0 から遠い側への四捨五入）
- `sqrt(r)`, `pow(a, b)`, `sin(r)`, `cos(r)`, `tan(r)`

---

## 7. 実行意味論（V53）と形式検証の対応

1. **`start(inputs)`**: 初期値を設定し、トップレベル初期状態から葉状態まで `entry`（外→内）を実行 → `auto` 遷移を収束まで実行 → 全アクティブ状態の `invariant` を検査。
2. **`dispatch(event, args, inputs)`**: 一致する遷移のうちガード真かつ最優先の 1 つを発火（`exit` 内→外 → `action` → `entry` 外→内 → `auto` 収束 → `invariant` 検査）。候補なしは `EVENT_UNHANDLED`、全ガード偽は `EVENT_GUARD_REJECTED`（どちらも状態を変更しない正常リジェクト）。
3. **`advance(d)`**: 期限到来したタイマーを期限昇順（同期限は名前順）に発火。タイムアウトを受け取る遷移がなければエラー。
4. **Stateprove の保証**:
   - **数学的安全性**: あらゆる操作列・入力値に対して `INVARIANT_FALSE` / `TRANSITION_AMBIGUOUS` / `NON_PROGRESS_LOOP` / ゼロ除算 / 未処理タイムアウトが起きないことを IC3ia で記号証明（`PROVED` / `PROVED_EXACT_REALS`）。
   - **53-bit オーバーフロー検査**: すべての `int` / `duration` が JS 安全整数 $\pm(2^{53}-1)$ に収まるかを検証。`NONE` は検査範囲内で安全、`NOT_EXCLUDED` は未確定、`SKIPPED` は未検査です。

数学的に `PROVED` でも、`overflow.result` が `FOUND` なら安全整数範囲を超えるため、CLI は終了コード1を返します。`overflow.witness` がある場合、`firstUnsafeDispatch` は最初に範囲を超える操作番号を10進文字列で示します。`INDUCTIVE_PATH` は繰り返し部分を帰納的に検査した経路、`REPLAYED_PATH` は実際に再生した経路です。XStateの実アクターで再生を要求して長さの上限を超えた場合は `UNKNOWN`（`REPLAY_LIMIT`）になります。

---

## 8. 最小サンプル

```dpp
language dpp 1.0;

model BoundedCounter {
  var count: int = 0;
  event INC;
  event RESET;

  initial S;
  state S {
    invariant count >= 0 AND count <= 10;
  }

  transition Inc from S on INC internal priority normal {
    guard count < 10;
    action { count = count + 1; }
  }
  transition Reset from S on RESET internal priority normal {
    action { count = 0; }
  }
}
```

検証コマンド:
```bash
node packages/cli/bin/stateprove.cjs BoundedCounter.dpp --lang ja --verify-cert
```
