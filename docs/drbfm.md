# Design Review Based on Failure Mode (DRBFM)

Use a Git checkout with Node.js 22 and run `npm ci --ignore-scripts`.
Review one proposed change at a time. For example, a faster proof might skip
a reachable error. Test an unsafe model and replay the failing operation.
The review tool runs repository tests, so use it only in a trusted checkout.

1. Fetch `origin/main` and integrate it into your branch. Give the review a
   unique ID such as `timer-order`. Create `reviews/drbfm/timer-order.json`
   with the example below. Replace the base with `git rev-parse origin/main`.
2. Run `plan` and cover every listed file. Describe each failure mode, effect
   and test ID. Register new tests in [pack-targets.json](../tests/pack-targets.json)
   with `targets` and `what`. For optional candidates that do not apply, add
   `"notChosen": [{"packs":["example"],"why":"..."}]`. Required tests cannot
   be excluded. Dynamic dependencies may need manual registration.
3. Check the selection, run it and commit the table, changed files and
   `reviews/drbfm/runs/timer-order.json` together. Run `gate` on a clean
   branch. Update the base and repeat the run if main moves or you edit files.

~~~json
{
  "schema": "stateprove-drbfm/1",
  "release": "timer-order",
  "base": "REPLACE_WITH_FULL_BASE_SHA",
  "choice": "table",
  "forUser": true,
  "changes": [{
    "id": "timer",
    "files": ["packages/core/src/timer-plan.cjs"],
    "change": "Change the order of timer checks",
    "failureModes": [{
      "mode": "An expired timer is ignored",
      "effect": "A reachable failure goes undetected",
      "tests": ["timer-plan", "proof-planning"]
    }]
  }]
}
~~~

~~~sh
npm run drbfm -- plan timer-order
npm run drbfm -- check timer-order
npm run drbfm -- tests timer-order
npm run drbfm -- run timer-order
npm run drbfm -- verify timer-order
# After committing the changes and record
npm run drbfm -- gate
~~~

Selection includes mandatory checks and rotates older tests using previous
runtimes. The rotation budget defaults to 20 minutes, or 60 for foundational,
user-facing or uncertain changes. It does not limit individual tests.
Use `"all": {"why":"..."}` to run every registered pack. See the
[worked example](../reviews/drbfm/proof-review.json). Review files are
append-only. CI checks the base, selected packs and file digest when a PR
touches the review directory. Local records are self-reported. CI still runs
its regular independent checks. Keep private logs and personal data out of reviews.

## 日本語

Git で取得した作業ツリーで Node.js 22 を使い、`npm ci --ignore-scripts` を実行します。
試験はコードを実行するため、信頼できる作業ツリーで行ってください。

1. 最新の `origin/main` を取り込み、上の例の `base` をそのコミットの完全な SHA に置き換えます。ファイル名と `release` は未使用の同じ識別子にします。
2. `plan` の対象ファイルに対して、変更、想定する不具合、影響、試験を記入します。新しい試験と動的な依存先は `tests/pack-targets.json` に登録します。必須以外の候補を外す場合は `notChosen` に理由を書きます。
3. `check` と `tests` で内容を確認し、`run` で実行して `verify` で照合します。必須試験に加えて、過去の所要時間から長く実行していない試験も選びます。輪番の目安は通常20分、基盤変更・利用者向け変更・影響不明の場合は60分です。
4. 変更とレビュー表、実行記録を一緒にコミットし、作業ツリーがクリーンな状態で `gate` を実行します。基準や内容が変わったら再実行します。過去の表と記録は編集しません。

レビューを含むPRではCIが基準・対象・記録の整合性を検査します。実行記録は自己申告で、通常のCIも実行します。個人情報や非公開のログは記載しないでください。
