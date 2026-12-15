# Lean 4 研究資料

[定理と実装の対応](implementation.md) · [English](../../docs/research.en.md)

SML の `math/` から、検証器の健全性、探索の再利用、数値意味論の境界を調べるための証明を収録しています。

| 研究テーマ | 主な定理 | 対象と前提 |
| --- | --- | --- |
| 独立した SMT 証明書検証 | `checkSMTUnsat_sound`、`checkNumericSourceUnsat_sound` | 受理した証明書から、Lean 上で表したクエリの充足不能性を導きます。線形算術の矛盾検査と RUP の補題を合成します。 |
| Houdini による不変条件候補の選択 | `houdini_run_preserves_inductive`、`houdini_fixpoint_greatest` | 初期状態または遷移の反例で候補を除外し、候補リスト内の帰納的な部分集合を保存します。 |
| イベント別の不変条件と時刻上限 | `per_event_noerr_iff`、`timer_starts_max_headroom` | イベント別のエラー排除を合成し、非負のタイマー期間に必要な安全整数の時刻余裕をまとめて評価します。 |
| 合成到達可能性と探索の枝刈り | `productReachability`、`sharedTraceIff`、`coveredReachability` | 独立な局所遷移の積や、共有イベントと局所遷移を分けられる系を扱います。包含で展開を省いた場合の反例復元の条件も扱います。 |
| 実数モデルと binary64 の差 | `exact_safe_float_unsafe`、`float_safe_exact_unsafe` | 正規の正値と丸めを使った小さなモデルで、実数と binary64 の安全性が両方向で食い違う反例を与えます。 |

これらの定理の結論は Lean で定義したモデルと各定理の仮定に対して成り立ちます。JavaScript 実装や V53 との対応付け、SML が生成した証明書の再生は、上流の実装と試験を含む別の検証対象です。

## 追加の証明

| 証明原典 | テーマ | 再利用できる結果 |
| --- | --- | --- |
| [`SML_C_IC3ia_Lean_Bridge.lean`](SML_C_IC3ia_Lean_Bridge.lean) | IC3ia 証明書の骨格 | タイマー進行と自動遷移の燃料付きループで中間不変条件を保ち、操作境界の到達可能性・エラー排除につなげます。 |
| [`SML_C_MBP_LIA.lean`](SML_C_MBP_LIA.lean) | 整数線形算術のモデルベース射影 | 剰余クラスで分岐を選び、モデルの保存、射影の健全性、分岐全体の被覆を示します。 |
| [`SML_Multi_Counter_Abstraction.lean`](SML_Multi_Counter_Abstraction.lean) | 多カウンタの有限抽象化 | カウンタごとのカットオフと到達可能性保存の条件、単純なカットの反例を扱います。 |
| [`SML_Orbit_Quotient.lean`](SML_Orbit_Quotient.lean) | 対称性による状態空間の商 | 始点・遷移・不良状態を保つ対称性の軌道代表による到達可能性保存を示します。 |
| [`SML_Five_Verification_Theorems.lean`](SML_Five_Verification_Theorems.lean) | 最短反例と重み付き要約など | 要約辺の展開と実経路の被覆を仮定し、元の操作数で測った最短反例が保存される条件を扱います。 |
| [`SML_Parameterized_Cutoff_Theorem.lean`](SML_Parameterized_Cutoff_Theorem.lean) | 対称ロックの検証カットオフ | 単一ロックを共有する対称クライアントの相互排他を、定義されたプロトコルの2クライアントモデルに帰着します。 |
| [`SML_Real_Equality.lean`](SML_Real_Equality.lean) | binary64 と実数の比較 | 値と差が表現範囲内にある格子、および比較境界から十分離れている場合の一致条件を示します。 |

追加分も同じ SML コミットの `math/` から収録しています。

## 探索最適化と適用限界

| 証明原典 | テーマ | 再利用できる結果 |
| --- | --- | --- |
| [`SML_B_Gap_Order.lean`](SML_B_Gap_Order.lean) | ギャップ支配による枝刈り | ギャップ順序の規則と上方閉な不良集合を仮定し、支配による枝刈りの正しさを示します。ギャップ幅を打ち切って同一視すると反例を見落とすケースも含みます。 |
| [`SML_B_Prune_Size.lean`](SML_B_Prune_Size.lean) | 枝刈り後の状態数の下界 | 有界な2カウンタ系で到達状態どうしの支配が等値に退化することを示します。下記の Python 実験では状態数を照合します。 |
| [`SML_B_Prune_Anchor.lean`](SML_B_Prune_Anchor.lean) | 上下界つき枝刈りの限界 | 固定した上下界の間にある値では支配が等値に退化します。規則が読む上限を比較から外すと不良状態を見落とす反例を含みます。 |
| [`SML_C_Obs_Pruning.lean`](SML_C_Obs_Pruning.lean) | SMT 呼び出しの削減 | 観測の並べ替えと含意による枝の省略が代表値の被覆を保つこと、同じ式に対する整列した閾値が高々 k+1 の実現可能パターンに収まることを示します。 |
| [`SML_Transition_Open_Problem_Fragments.lean`](SML_Transition_Open_Problem_Fragments.lean) | 固定サイクルの一括判定 | 一定の正の増分でゼロに到達する条件と、固定サイクルを繰り返すカウンタの非負性を最初と最後の周回の情報で判定する条件を扱います。 |

追加分の出典は同じ SML コミットの `math/` です。[有界カウンタの枝刈り実験](../../benchmarks/pruning/) は Python 3 で実行できます。

## 再検証

[elan](https://github.com/leanprover/elan) を用意し、リポジトリのルートから実行します。Lean コアと標準ライブラリを使用します。SMT 証明書の再生には Node.js 20 以上も必要です。

```sh
elan toolchain install leanprover/lean4:v4.19.0
elan toolchain install leanprover/lean4:v4.25.0
bash research/lean/check.sh
```

スクリプトは上流の CI に合わせ、一般の証明を Lean 4.19.0、SMT 証明書関連の3モジュールを Lean 4.25.0 でコンパイルします。`sorry` の診断が出れば失敗します。最後に SMT ソルバから7件の証明書を生成し、Lean の `#guard` で受理ケースと改変した証明書の拒否ケースを確認します。[UNSAT 記録コーパス](../../benchmarks/smt-unsat/) の再生は Node.js で別に実行できます。対象モジュールの `import` と対応する `#print axioms` を Lean ファイルに記述すると、個別の定理の公理依存を調べられます。

## 出典

SML_ で始まる19ファイルを SML のコミット `70087aecd0abdd13d2b8d2dd64caa603e7a7eeba` から収録しています。引用には元ファイルとコミットを併記してください。

- [`SML_C_Houdini.lean`](SML_C_Houdini.lean)
- [`SML_C_BuildTimed_Split.lean`](SML_C_BuildTimed_Split.lean)
- [`SML_Compositional_Reachability.lean`](SML_Compositional_Reachability.lean)
- [`SML_Binary64_vs_Reals.lean`](SML_Binary64_vs_Reals.lean)
- [`SML_Linear_Proof_Checker.lean`](SML_Linear_Proof_Checker.lean)
- [`SML_Rup_Soundness.lean`](SML_Rup_Soundness.lean)
- [`SML_SMT_Certificate.lean`](SML_SMT_Certificate.lean)

このディレクトリは現時点で非公開の Stateprove リポジトリに収録しています。公開時の再配布条件は SML 側の権利者と確認してください。

## Stateprove の並行表

[ParallelCertificate.lean](ParallelCertificate.lean) は Stateprove 独自の証明です。Lean 4.19.0 の Init だけを使います。

```sh
lean research/lean/ParallelCertificate.lean
```

- checked_safe は初期状態、全遷移に対する閉包、禁止条件の排除から到達状態の安全性を導きます。デッドロック検査では進行可能性も要求します。
- replay_run はイベント列の受理から実際の到達を示します。
- reduced_safe は縮約前の各ステップを縮約後に移せること、違反が保存されることを仮定します。デッドロックを検査する場合は元の停止状態が縮約後にも停止することを別途要求します。Exchange は一度だけ動く2台を完了台数に写す例です。

これは検査条件の数学的な証明です。JSON パーサーや JavaScript コードの等価性、全ての POR 実装に対する仮定の成立までは検証していません。検査器は縮約前の表で閉包を確認します。
