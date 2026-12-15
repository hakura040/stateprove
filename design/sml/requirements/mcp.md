# MCP Server Session Requirements

Requirements for the stdio JSON-RPC 2.0 MCP session lifecycle, mapped to `packages/cli/src/mcp.cjs` and `packages/cli/src/mcp-session-machine.cjs`.

## MCP-LIFECYCLE
- One `McpSession` instance governs each stdio MCP server session (`startMcpServer` / `createMcpSession`).
- Before `initialize` is received (`Open.AwaitingInit`):
  - `initialized` is `false`.
  - `ping` requests (`REQUEST(isPing: true)`) are answered immediately (`PingEarly`).
  - Any other request (`REQUEST(isPing: false)`) is rejected with JSON-RPC error `-32002` (`RejectEarly`).
- On the first `initialize` request (`INITIALIZE`):
  - Transitions to `Open.Started.Initializing`, sets `initialized = true`, and replies with server capabilities (`Initialize`).
- On a duplicate `initialize` request while already `Open.Started`:
  - Stays in `Open.Started` and replies with JSON-RPC error `-32600` (`InitializeAgain`).
- On `notifications/initialized` while in `Open.Started.Initializing` (`INITIALIZED`):
  - Transitions to `Open.Started.Ready` (`Initialized`); produces no JSON-RPC response (notification).
- Any non-initialize request while in `Open.Started` (`REQUEST`):
  - Dispatches to the MCP method handler (`Serve`: `ping`, `tools/list`, `tools/call`, or `-32601` for unknown methods).
- When stdin closes (`CLOSED`) from any `Open` substate:
  - Transitions to `Closed` (`Close`) and releases session resources.
