# Order 101 / 101回目の注文

[StackBlitz](https://stackblitz.com/github/hakura040/stateprove/tree/main/examples/compare?startScript=start) · [XState v6 beta](https://hakura040.github.io/stateprove/xstate-v6.html)

Run in this folder with Node 22 / Node 22 でこのフォルダから実行

~~~sh
npm install
npm start
~~~

The example executes local TypeScript. Only run trusted code. It checks the
same XState v6 beta.12 machine after every TAKE in one 100-event trace.
The test ends at zero. Stateprove finds a concrete counterexample and the real
actor confirms −1 on order 101. Extending the test by one order also finds
the bug. This is a depth limit, not a random-test benchmark. The corrected
guard is the only change. PROVED applies to that model and its invariant.

信頼できるコードで実行してください。100回連続で注文し、毎回在庫を検査します。
100回目は在庫0で合格し、101回目の反例を実アクターで確認します。
通常のテストも101回まで延ばせば検出できます。乱択テストの比較ではありません。
修正版はガードだけを変え、在庫が負にならないことをモデル上で証明します。
