# Stateprove による DPP 仕様作成と検証

[English](SKILL.md) · [MCP 設定](../../docs/mcp.md) · [言語仕様](../../docs/dpp-language.md)

1. プロトコルや承認、再試行の要件から、初期状態、イベント、外部入力、再送、禁止する状態を具体化する。未確認の前提を列挙する。
2. language dpp 1.0; に続けてモデルを1つ書く。論理演算は AND、OR、XOR、NOT。比較は x >= 0 AND x <= 10 のように分ける。enum の要素はセミコロンで終える。実数のゼロは 0.0 とし、整数変換には to_real を使う。
3. 複合状態の initial は直接の子の名前。遷移にはトップレベルからのパスを使い、優先度と波括弧を明記する。guard は action の前。状態を変更しない場合は internal、遷移先を指定する場合は external to を使う。
4. MCP の review_dpp を引数なしで呼ぶと雛形が得られる。実際の要件に書き換え、source に仕様本文を渡す。check_dpp で構文と型を検査し、fix_dpp の提案は適用前に確認する。
5. prove_dpp で検証する。FAILS では直前の状態と入力を調べ、[回帰テストを保存](../../docs/first-proof.md)してから修正する。合格のために不変条件を弱めない。UNKNOWN や NOT_EXCLUDED は未解決として伝える。証明の範囲と証明書の検査結果も明記する。

CLI では npm ci 後に次を実行する。model.dpp は対象のファイルに置き換える。

~~~sh
node packages/cli/bin/stateprove.cjs --lang ja check model.dpp
node packages/cli/bin/stateprove.cjs --lang ja model.dpp --explain
node packages/cli/bin/stateprove.cjs --lang ja model.dpp --strict-ci --verify-cert
~~~
