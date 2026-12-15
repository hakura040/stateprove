#!/usr/bin/env node
'use strict';
const { runCli } = require('../src/cli.cjs');
const code = runCli(process.argv.slice(2));
// undefined: the MCP server is running (before: --mcp with an error exited 0, as every code was ignored when --mcp was given)
if (code !== undefined) {
  process.exitCode = code;
}
