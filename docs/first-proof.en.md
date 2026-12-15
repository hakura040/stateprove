# Your first proof — prevent duplicate charges

[Guides](index.en.md)

**English** · [日本語](first-proof.md)

Follow the [installation instructions](../README.en.md#run-from-source). Use the same Bash session from the repository root throughout. Work on a temporary copy of the example. Only run generated tests from trusted models.

## 1. Read the requirement

In [payment.dpp](../benchmarks/consumer/payment.dpp), Waiting requires charges == 0. Paid requires charges == 1 even if the customer confirms twice. Pay handles the first confirmation and Duplicate handles retries.

~~~bash
set -eu
export STATEPROVE_LANG=en
cli=packages/cli/bin/stateprove.cjs
work=$(mktemp -d ./proof-demo.XXXXXX)
cp benchmarks/consumer/payment.dpp "$work/model.dpp"
node "$cli" check "$work/model.dpp"
~~~

A successful check means the model compiled. The next step checks the behavior.

## 2. Save the counterexample

~~~bash
expect_failure() {
  if "$@"; then return 1; else test "$?" -eq 1; fi
}
expect_failure node "$cli" "$work/model.dpp"
expect_failure node "$cli" "$work/model.dpp" --emit-node-test > "$work/regression.test.cjs"
test -s "$work/regression.test.cjs"
export STATEPROVE_MODEL="$work/model.dpp"
expect_failure node --test "$work/regression.test.cjs"
~~~

The second CONFIRM changes charges from 1 to 2. Expect INVARIANT_FALSE and exit code 1. The helper checks for this specific exit code. Keep the generated test unchanged when you fix the model.

To inspect the state before failure, run `node packages/cli/bin/stateprove.cjs benchmarks/consumer/payment.dpp --explain --lang en` in a separate shell. It exits with code 1. Review trace values before posting them to a public log.

## 3. Fix the transition and verify again

Keep the Paid invariant. Change the Duplicate action to set charges to 1 so a retry preserves the value.

~~~bash
node -e 'const fs=require("node:fs"),p=process.env.STATEPROVE_MODEL,s=fs.readFileSync(p,"utf8");fs.writeFileSync(p,s.replace(/(transition Duplicate[^}]*?)charges = charges \+ 1;/,"$1charges = 1;"))'
node --test "$work/regression.test.cjs"
node "$cli" "$work/model.dpp" --strict-ci --verify-cert
~~~

The same regression test now passes. The strict check also requires PROVED, integer overflow NONE and a verified certificate. In CI, keep the regression test and run both checks against your project model. Treat exit code 2 as unresolved. The example models the number of charges, not the behavior of an external payment provider.
