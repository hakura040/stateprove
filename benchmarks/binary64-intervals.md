# Rounded interval induction / 丸めを含む区間帰納法

Recheck the 27 numeric and resource cases from the public 326-model corpus
on Node 24 with a 120 s per-model budget. The ordinary proof must succeed
and exclude integer overflow before the additional check can report PROVED.
A negative interval check means the interval was insufficient.

公開326件のうち、実数限定22件と未確定・未対応の5件を対象にした。
Node 24、各120秒で既定と binary64Box 有効時の結果を比較した。
追加検査が成功した6件はいずれも既定では PROVED_EXACT_REALS。
残る21件の判定に変更はなかった。

| With binary64Box | Models (public filename stems, omitting numeric prefixes) | Reason / 理由 |
|---|---|---|
| PROVED | Ratio, SpeedTime, RealDivBoundSafe, RealMulBoundSafe, RealMathDiv, Tight | Closed rounded intervals / 丸め後も範囲内 |
| PROVED_EXACT_REALS | MulBounded, Steps, Eighth, CongestionControl, Acc | State or integer dependencies / 複数の条件や整数との関係 |
| PROVED_EXACT_REALS | RealDivSafe, RealMulSafe, RealMultiBranchSafe, RealSquareSafe | Unrestricted arithmetic or multiple writes / 入力範囲や複数代入 |
| PROVED_EXACT_REALS | Tan, Pow2Safe, BuiltinSqrt, SinRange, SqrtAndSciRealSafe, TrigRangeSafe, TanAndGeneralPowSafe | No assumed rounding bound for these functions / 関数の誤差上界を仮定しない |
| NOT_CONFIRMED | Big, FloatEq, SinEdge | Symbolic witness unconfirmed by runtime / 実行で再現しない |
| NOT_SUPPORTED | Evals | Runtime reaches RESOURCE_EVALUATIONS / 評価上限に到達 |
| UNKNOWN | PowNearOne | Nonlinear obligation unresolved / 非線形の証明が未完了 |

Run from the public repository root with dependencies installed. This selects
the baseline categories dynamically. It is a focused comparison, not a full
release gate. The public inventory may change in later releases.

公開版のルートで依存関係を導入後に実行する。対象は既定判定から抽出するため、
モデルや検証器の更新によって件数が変わる。全件の回帰比較は別に実施する。

~~~js
const { readFileSync } = require('node:fs');
const { proveDpp } = require('@stateprove/dpp');
for (const {path} of require('./benchmarks/prove/manifest.json').cases) {
  const src = readFileSync(path, 'utf8');
  const base = proveDpp(src, {timeoutMs: 120000});
  if (['PROVED','FAILS'].includes(base.result)) continue;
  const opt = proveDpp(src, {timeoutMs: 120000, binary64Box: true});
  console.log(path, base.result, opt.result, opt.realInterval?.method);
}
~~~

Default regression run against c5bbcf7 (Node 24.22.3, paired processes,
120 s per proof): all 326 verdicts matched. Aggregate elapsed time was
629.649 s before and 627.414 s after (−0.4%). This is one run.

既定設定の回帰比較は全326件で判定一致。実行時間は旧版629.649秒、新版627.414秒。
単回測定のため速度改善の保証には使わない。
