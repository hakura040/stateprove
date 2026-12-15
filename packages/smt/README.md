# @stateprove/smt

Node.js 20+ · [CLI guide / 利用手順](https://github.com/hakura040/stateprove/blob/main/packages/cli/README.md) · [Limits](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.en.md) · [保証範囲](https://github.com/hakura040/stateprove/blob/main/docs/compatibility.md)

Before publication, install all five matching archives from your distributor or run `npm ci` at the checkout root. Registry commands apply after publication.
公開前は同一版の5配布物またはリポジトリ直下の `npm ci` を使用してください。

SMT-LIB2 を扱う純 JavaScript ソルバです。SML から CDCL(T)、有理数演算、Simplex、ビットベクトル展開、独立 UNSAT 検査器を移植しました。

ワークスペースのルートで `npm ci` を実行したあと、Node.js から使用できます。

```js
const { runText } = require('@stateprove/smt');
const { checkProof } = require('@stateprove/smt/check-unsat');

const { answers, solver } = runText(
  '(declare-const x Int) (assert (< x 0)) (assert (> x 0)) (check-sat)',
  { proof: true }
);
console.log(answers, checkProof(solver.proof, { assumptions: [] }).ok);
```

独立検査器は、渡された入力節と理論補題・学習節からログの結論を検査します。

移植元のリビジョンは `70087aecd0abdd13d2b8d2dd64caa603e7a7eeba` です。再生にはルートで `npm run test:smt` を実行します。
