# 100回のランダムテストと12連続リトライ

ルートで npm ci 後に npm run demo:v6。公式テストの依存はこのフォルダーのみに導入する。ネットワークまたはキャッシュが必要。

RETRY が加算し RESET が0に戻すカウンターに「11以下」の制約を置いた。XState 6.0.0-beta.12、@xstate/test 2.0.0-beta.7、fast-check 4.9.0。propertyTest の seed=1、numRuns=100、maxCommands=40 で実装側の read でも制約を検査した。観測最大は11。Stateprove は12連続の反例を列挙して実 Actor で再現した。

対照として xstate/graph も stopWhen を10から12へ広げると発見できる。Stateprove も深さ10では UNKNOWN。乱数や上限を変えると結果は変わり得る。有限探索の範囲とサンプリングの違いを示す例で、無界の証明や性能の優越性を示すものではない。
