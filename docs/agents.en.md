# Verify AI-generated XState code with MCP

[English](agents.en.md) · [日本語](agents.md) · [MCP](mcp.en.md)

Catch duplicate charges with a local Stateprove server for Claude Code or Codex. Only submit non-sensitive inputs. Your AI client may transmit code to its provider. Static proof does not execute the submitted TypeScript. Actor replay executes trusted project code and requires separate authorization.

Use Node 22 and a POSIX shell. Select one client. The first start downloads the pinned npm package.

## Claude Code

~~~sh
claude mcp add --transport stdio --scope local stateprove -- npx -y @stateprove/cli@0.4.0 --mcp --lang en
claude mcp get stateprove
~~~

## Codex

~~~sh
codex mcp add stateprove -- npx -y @stateprove/cli@0.4.0 --mcp --lang en
codex mcp get stateprove
~~~

Restart the client and confirm prove_xstate_v6 is listed. To remove the server use `claude mcp remove stateprove --scope local` / `codex mcp remove stateprove`.

## Review a duplicate charge

~~~sh
git clone https://github.com/hakura040/stateprove.git
cd stateprove
npm ci --ignore-scripts
node examples/agent/review.cjs
~~~

The AI-written draft increments the charge count on every confirmation. Two CONFIRM events yield FAILS. The fix ignores duplicates. PROVED applies only to the corrected model and invariant, not to an external payment gateway.

In the checkout, give the agent this prompt

> Check that charges never exceed one. Read examples/agent/draft.ts as text and call prove_xstate_v6. Show the counterexample. Keep the invariant unchanged and recheck examples/agent/fixed.ts. Do not execute either file.

## Optional project skill

Review the skill before installing. Choose the matching pair of commands. Existing directories are preserved.

~~~sh
# Claude Code
mkdir -p .claude/skills
test -e .claude/skills/stateprove-review || cp -R skills/stateprove-review .claude/skills/

# Codex
mkdir -p .agents/skills
test -e .agents/skills/stateprove-review || cp -R skills/stateprove-review .agents/skills/
~~~

[SKILL.md](../skills/stateprove-review/SKILL.md) · [DPP](../skills/stateprove-dpp/SKILL.md)
