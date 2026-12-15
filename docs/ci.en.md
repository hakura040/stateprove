# Catch gaps in CI

[Guides](index.en.md)

[日本語](ci.md) · [CLI](cli.en.md) · [Support](compatibility.en.md)

## Establish a baseline

Run npm ci at the root of a trusted checkout. verify executes imported code. Replace payment and messaging effects with test doubles.

~~~sh
node packages/cli/bin/stateprove.cjs inspect examples/project
node packages/cli/bin/stateprove.cjs verify examples/project --strict-ci --json > actual.json
~~~

Check candidates against the intended file list. Save the first reviewed actual.json as reviewed.json. Recreating both files from the same run hides regressions.

## Check each change

~~~sh
node packages/cli/bin/stateprove.cjs verify examples/project --strict-ci --json > actual.json
node packages/cli/bin/stateprove.cjs compare reviewed.json actual.json
node packages/cli/bin/stateprove.cjs examples/payment-checkout.dpp --strict-ci --verify-cert --json > proof.json
~~~

Propagate every failure and save JSON even when a step fails. Strict verify rejects unchecked candidates. Strict DPP requires proof, safe integers and a checked certificate. Run separately with --sarif for locations or --junit for test reports. Protect sensitive event data.

## Investigate a change

- FAILS means inspect the first violation, fix it and rerun the same input.
- UNKNOWN means check budgets, event domains, dependencies and missing files. EXHAUSTED is scoped to the configured exploration.
- For Blocked inspect reasons and changes. Review added or removed files, predicates and event changes before replacing the baseline.
- Compare revisions using the same CLI. Regenerate legacy reports from reviewed sources. Roll back manifests, lockfile, archives and baseline together.

Use init to generate a GitHub Actions example. See [installation and troubleshooting](../packages/cli/README.md).

## Proof scope and Lean output

Static XState JSON includes hashes of the source and translated model. The compare command
rejects legacy PROVED reports with missing scope. Keep the previous report, rerun the
same inputs and review the differences before replacing the baseline.

--emit-lean exits 2 when it cannot generate a full DPP IC3 certificate.
--certify-lean exits 0 only after Lean accepts the proof and the axiom checks pass.
Use a fresh --lean-out path and consume the file only on success.
Do not combine --property with Lean, solver exports or ablation flags.
