# 証明性能の測定 / Proof benchmarks

[一覧](manifest.json) は単独で読める326件の入力を収録しています。
[新規モデル](models/)314件と既存の例・試験入力12件です。
コード生成用モデルは対象外です。ファイル番号は識別用で、難易度順ではありません。

The [manifest](manifest.json) lists 326 standalone inputs, including 12 existing fixtures.
Paths are relative to the repository root. Each SHA-256 digest uses LF line endings.
Run these commands after installation. The last example intentionally returns exit code 1.

~~~sh
node --test tests/prove-corpus.test.cjs
node packages/cli/bin/stateprove.cjs benchmarks/prove/models/014-Guard2.dpp --timeout 10000 --json
node packages/cli/bin/stateprove.cjs benchmarks/prove/models/013-Count.dpp --timeout 10000 --json
~~~

Guard2 は証明成功、Count は反例を想定します。最後のコマンドの終了コードは1です。
比較時は同じ環境と時間制限を使い、判定・整数範囲・時間切れも記録してください。
追加時には他プロジェクトの生成元とモデル名・コメントや空白を除いた本体を照合してください。

Compare verdicts, overflow status and timeouts under the same conditions.
Before adding inputs, check model names and bodies against code generation sources
in other projects, ignoring comments and whitespace. The inventory test checks
file integrity and parsing. It cannot establish provenance.
