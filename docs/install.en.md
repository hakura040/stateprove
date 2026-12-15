# Install in another project

[日本語](install.md) · [Guides](index.en.md)

## Install from npm

~~~sh
npm install -D -E @stateprove/cli@0.2.0
npx stateprove init
npx stateprove ts stateprove/stock.ts.txt
~~~

Expect `PROVED`. See [XState](compatibility.en.md) and [MCP](mcp.en.md).

## Build local archives

Start at the root of a [source checkout](../README.en.md#run-from-source). If you already have the five archives, use the [package guide](../packages/cli/README.md).

This Bash example creates a temporary consumer project. Keep the five tarballs together in your project so CI can resolve the same versions. For the v6 examples also install the [runtime alias](xstate-v6.en.md).

For ZIP downloads, run `npm ci` in the extracted folder containing package.json. Run `npm run ci` to test the checkout. The steps below also work when the npm registry returns E404 for Stateprove.

~~~bash
(
  set -e
  app=$(mktemp -d)
  mkdir "$app/vendor"
  npm pack --workspaces --pack-destination "$app/vendor"
  cp examples/payment-checkout.dpp "$app/model.dpp"
  cd "$app"
  npm init -y
  npm install -D -E ./vendor/*.tgz xstate@5.33.5
  ./node_modules/.bin/stateprove model.dpp --lang en --strict-ci --verify-cert
)
~~~

In your own project, run `npx stateprove init` and `npx stateprove doctor`. The samples use .ts.txt by default. [Configure CI](ci.en.md).
