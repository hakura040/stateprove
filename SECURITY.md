# Security Policy

## Supported Versions

| Version | Supported |
| --- | :---: |
| `0.2.x` | Yes |
| `0.1.x` | Yes |

## Reporting a Vulnerability

If you discover a security vulnerability in Stateprove (including the `.dpp` / Mermaid / SCXML / XState parsers, CLI, MCP server, Browser Playground, or VS Code extension), **please do not open a public GitHub issue**.

Use the **Report a vulnerability** button under Security → Advisories when available.

- https://github.com/hakura040/stateprove/security/advisories/new

If private reporting is unavailable, ask a maintainer to enable it using a public issue titled “Private reporting request”. Include no vulnerability details, code or attachments in that issue.

Please include:
- A description of the vulnerability and its potential impact
- Minimal reproduction steps or a sample input file (`.dpp`, `.mmd`, `.scxml`, XState config, etc.)
- The affected package and Node.js / browser version

We will acknowledge receipt and work with you on a coordinated fix and disclosure.

## Scope Notes

- **Soundness bugs** (e.g., an unsound `PROVED` result on an unsafe model) are treated as high-priority correctness issues and can be reported via regular GitHub Issues unless they enable code execution or XSS.
- **Security bugs** include command injection in CLI / VS Code extension / MCP server, arbitrary file read/write, XSS in the Browser Playground or SVG output, and denial-of-service crashes outside configured timeouts.
