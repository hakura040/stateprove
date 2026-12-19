'use strict';
// Minimal zero-dependency stdio MCP (Model Context Protocol) server for Stateprove.
// Exposes `prove_dpp`, `prove_xstate`, `generate_lean`, and `certify_lean` tools for AI coding agents.
const {spawnSync} = require('node:child_process');
const {once} = require('node:events');
const dpp = require('@stateprove/dpp');
const dppLean = require('@stateprove/dpp/lean');
const xstate = require('@stateprove/xstate');
const { McpSessionMachine } = require('./mcp-session-machine.cjs');

const xstateTools = require('./mcp-xstate.cjs');
const repair=require('./mcp-repair.cjs');
const TOOLS = [
  repair.tool,
  ...xstateTools.tools,
  {
    name: 'review_dpp',
    description: 'Review DPP text without writing files. Omit source for a starter. Review edits before resubmitting.',
    inputSchema: {
      type: 'object', additionalProperties:false,
      properties: {source:{type:'string'}, timeoutMs:{type:'integer',minimum:1,maximum:30000}},
    },
  },
  {
    name: 'check_dpp',
    description: 'Check a .dpp 1.0 model for syntax/type errors and return rich diagnostics with didYouMean suggestions, hints, and copyable fix patches.',
    inputSchema: {
      type: 'object',
      properties: {
        source: { type: 'string', description: 'The .dpp model source code' },
      },
      required: ['source'],
    },
  },
  {
    name: 'fix_dpp',
    description: 'Automatically repair common .dpp 1.0 syntax mistakes and typos (e.g. && -> AND, missing semicolons, unqualified paths, misspelled names).',
    inputSchema: {
      type: 'object',
      properties: {
        source: { type: 'string', description: 'The .dpp model source code' },
        all: { type: 'boolean', description: 'If true, also apply heuristic typo/guess repairs (default false)' },
      },
      required: ['source'],
    },
  },
  {
    name: 'prove_dpp',
    description: 'Formally verify a .dpp state machine model using Stateprove pure-JS IC3ia + SMT solver.',
    inputSchema: {
      type: 'object',
      properties: {
        source: { type: 'string', description: 'The .dpp model source code' },
        timeoutMs: { type: 'integer', minimum: 1, maximum: 30000, description: 'Timeout in milliseconds, 1-30000 (default 30000)' },
        emitNodeTest: { type: 'boolean', description: 'Include a node:test regression for a confirmed model failure (no property)' },
        property: { type: 'string', description: 'Optional invariant expression to check' },
      },
      required: ['source'],
    },
  },
  {
    name: 'prove_xstate',
    description: 'Formally verify an XState v5 machine config JSON object using Stateprove.',
    inputSchema: {
      type: 'object',
      properties: {
        eventParameters: repair.eventParameters,
        config: { type: 'object', description: 'XState v5 machine configuration object' },
        timeoutMs: { type: 'integer', minimum: 1, maximum: 30000, description: 'Timeout in milliseconds, 1-30000 (default 30000)' },
        abstractEffects: { type: 'boolean', description: 'Abstract unsupported actions/effects as symbolic transitions (default false)' },
      },
      required: ['config'],
    },
  },
  {
    name: 'generate_lean',
    description: 'Generate Lean 4 operational semantics (V53 step/init/invariants) for a .dpp state machine model.',
    inputSchema: {
      type: 'object',
      properties: {
        source: { type: 'string', description: 'The .dpp model source code' },
        name: { type: 'string', description: 'Optional Lean 4 namespace/module name' },
      },
      required: ['source'],
    },
  },
  {
    name: 'certify_lean',
    description: 'Prove a .dpp model with IC3ia and issue a full Lean 4 proof certificate (init_ok, inv_reach, no_error).',
    inputSchema: {
      type: 'object',
      properties: {
        source: { type: 'string', description: 'The .dpp model source code' },
        name: { type: 'string', description: 'Optional Lean 4 namespace/module name' },
        verify: { type: 'boolean', description: 'Requires STATEPROVE_MCP_ALLOW_LEAN=1 to invoke the local lean CLI to check the certificate (default false)' },
        timeoutMs: { type: 'integer', minimum: 1, maximum: 30000, description: 'Timeout in milliseconds, 1-30000 (default 30000)' },
      },
      required: ['source'],
    },
  },
];

const {contentFor,toolsFor}=require('./mcp-language.cjs');
// The stdio adapter kills a tool process after 35 s (isolatedTool). Every budget, a Lean check included, stays within 30 s
// (before: a larger timeoutMs ended as "Tool failed" instead of UNKNOWN, and verify:true gave Lean its own full timeoutMs after the proof)
function toolBudget(value) {
  if (value === undefined) return 30000;
  if (!Number.isInteger(value) || value < 1 || value > 30000) throw new Error('Expected timeoutMs in 1..30000');
  return value;
}
function handleRequest(req,lang) {
  // JSON-RPC 2.0: a request is an object with jsonrpc "2.0" and a method; else -32600 (before: null threw, and was answered -32700)
  if (!req || typeof req !== 'object' || Array.isArray(req) || typeof req.method !== 'string') {
    return { jsonrpc: '2.0', id: req && typeof req === 'object' && !Array.isArray(req) && req.id !== undefined ? req.id : null, error: { code: -32600, message: 'Invalid Request' } };
  }
  // a notification (no id) is never answered, whatever its method (before: notifications/cancelled got a -32601 error)
  if (req.id === undefined) return null;
  const id = req.id;
  if (req.method === 'ping') return { jsonrpc: '2.0', id, result: {} };
  if (req.method === 'initialize') {
    return {
      jsonrpc: '2.0',
      id,
      result: {
        protocolVersion: '2024-11-05',
        capabilities: { tools: {} },
        serverInfo: { name: 'stateprove', version: require('../package.json').version },
      },
    };
  }
  if (req.method === 'notifications/initialized') return null;
  if (req.method === 'tools/list') {
    return { jsonrpc: '2.0', id, result: { tools: toolsFor(TOOLS,lang) } };
  }
  if (req.method === 'tools/call') {
    const params = req.params && typeof req.params === 'object' ? req.params : {};
    const name = params.name;
    // arguments null or absent is no arguments (before: null was kept, and args.source threw)
    const args = params.arguments && typeof params.arguments === 'object' ? params.arguments : {};
    try {
      const timeoutMs = toolBudget(args.timeoutMs);
      let data;
      const requireSource = () => {
        if (typeof args.source !== 'string' || !args.source.trim()) {
          throw new Error('Expected non-empty string argument "source"');
        }
        return args.source;
      };
      if (name === 'review_xstate_repair') {
        data = repair.review(args);
      } else if (name === 'prove_xstate_v6') {
        data = xstateTools.proveText(args);
      } else if (name === 'check_xstate') {
        data = xstateTools.checkRegistered(args,lang);
      } else if (name === 'review_dpp') {
        data = reviewDpp(args);
      } else if (name === 'check_dpp') {
        data = dpp.diagnoseDpp(requireSource());
      } else if (name === 'fix_dpp') {
        data = dpp.fixDpp(requireSource(), { all: !!args.all });
      } else if (name === 'prove_dpp') {
        const src = requireSource();
        const diag = dpp.diagnoseDpp(src);
        if (!diag.ok) {
          data = { result: 'COMPILE_ERROR', ...diag };
        } else {
          data = args.property
            ? dpp.proveDppProperty(src, { id: 'mcp-prop', kind: 'invariant', expression: args.property }, { timeoutMs })
            : dpp.proveDpp(src, { timeoutMs });
        }
        if (args.emitNodeTest === true) data.nodeTest = args.property ? null : require('./node-regression.cjs').nodeRegression(data);
      } else if (name === 'prove_xstate') {
        data = xstate.proveXState(args.config, { eventParameters:args.eventParameters, timeoutMs, abstractEffects: !!args.abstractEffects });
      } else if (name === 'generate_lean') {
        data = dppLean.generateLean(requireSource(), { ...(args.name ? { name: args.name } : {}) });
      } else if (name === 'certify_lean') {
        const src = requireSource();
        const end = Date.now() + timeoutMs;
        if (args.verify !== undefined && typeof args.verify !== 'boolean') throw new Error('Expected boolean verify');
        if (args.verify) {
          // a client may not start a local program unless the server allows it
          if (process.env.STATEPROVE_MCP_ALLOW_LEAN !== '1') {
            throw new Error('Local Lean execution disabled. Server requires STATEPROVE_MCP_ALLOW_LEAN=1');
          }
          // The proof and the Lean check share one budget, so the Lean process ends before the tool process is killed
          const r = dpp.proveDpp(src, { timeoutMs });
          data = (r.result === 'PROVED' || r.result === 'PROVED_EXACT_REALS') && r.invariant
            ? dppLean.certifyIc3(src, { ...(args.name ? { name: args.name } : {}), invariant: r.invariant, lean: process.env.STATEPROVE_LEAN || 'lean', timeoutMs: Math.max(1, end - Date.now()) })
            : { ok: false, result: 'UNCHECKED', proofResult: r.result || 'UNKNOWN', why: r.message || r.why || 'Model was not proved with an inductive invariant' };
        } else {
          const r = dpp.proveDpp(src, { timeoutMs });
          if ((r.result === 'PROVED' || r.result === 'PROVED_EXACT_REALS') && r.invariant) {
            const built = dppLean.buildIc3Certificate(src, r.invariant, { ...(args.name ? { name: args.name } : {}) });
            data = { ok: true, result: r.result, lean: built.lean, shape: built.shape };
          } else {
            data = { ok: false, result: r.result, code: r.code, message: r.message };
          }
        }
      } else {
        return { jsonrpc: '2.0', id, error: { code: -32602, message: 'Unknown tool: ' + name } };
      }
      return {
        jsonrpc: '2.0',
        id,
        result: { content: contentFor(data,lang) },
      };
    } catch (e) {
      return {
        jsonrpc: '2.0',
        id,
        result: { isError: true, content: [{ type: 'text', text: String(e && e.message ? e.message : e) }] },
      };
    }
  }
  return { jsonrpc: '2.0', id, error: { code: -32601, message: 'Method not found: ' + req.method } };
}

function createMcpSession(lang, request = handleRequest) {
  const machine = new McpSessionMachine();
  machine.start();
  const send = (ev, args = {}) => machine.dispatch(ev, args);

  function handleMessage(req) {
    if (!req || typeof req !== 'object' || Array.isArray(req) || typeof req.method !== 'string') {
      return {
        jsonrpc: '2.0',
        id: req && typeof req === 'object' && !Array.isArray(req) && req.id !== undefined ? req.id : null,
        error: { code: -32600, message: 'Invalid Request' },
      };
    }
    if (req.id === undefined) {
      if (req.method === 'notifications/initialized') {
        const r = send('INITIALIZED');
        for (const tr of r.fired || []) {
          switch (tr) {
            case 'Initialized':
              break;
          }
        }
      }
      return null;
    }
    const id = req.id;
    const r = req.method === 'initialize'
      ? send('INITIALIZE')
      : send('REQUEST', { isPing: req.method === 'ping' });
    if (!r.ok) {
      return { jsonrpc: '2.0', id, error: { code: -32000, message: 'Session closed' } };
    }
    for (const tr of r.fired || []) {
      switch (tr) {
        case 'Initialize':
          return request(req, lang);
        case 'InitializeAgain':
          return { jsonrpc: '2.0', id, error: { code: -32600, message: 'Server already initialized' } };
        case 'PingEarly':
          return { jsonrpc: '2.0', id, result: {} };
        case 'RejectEarly':
          return { jsonrpc: '2.0', id, error: { code: -32002, message: 'Server not initialized' } };
        case 'Serve':
          return request(req, lang);
      }
    }
    return null;
  }

  function close() {
    const r = send('CLOSED');
    for (const tr of r.fired || []) {
      switch (tr) {
        case 'Close':
          break;
      }
    }
  }

  return {
    handleMessage,
    close,
    get state() { return machine.state; },
  };
}

// Only the stdio adapter uses a subprocess. Session events remain in McpSession.
const MAX_INPUT = 1024 * 1024;
const MAX_OUTPUT = 4 * MAX_INPUT;
const rpcError = (id, code, message) => ({jsonrpc:'2.0',id,error:{code,message}});

function isolatedTool(req, lang) {
  if (req.method !== 'tools/call') return handleRequest(req, lang);
  const env = {};
  for (const key of ['PATH','SystemRoot','HOME','USERPROFILE','TMPDIR','TEMP','TMP','LANG',
    'STATEPROVE_MCP_ALLOW_LEAN','STATEPROVE_LEAN','ELAN_TOOLCHAIN','ELAN_HOME']) {
    if (process.env[key]) env[key] = process.env[key];
  }
  if (req.params?.name === 'check_xstate' && process.env.STATEPROVE_MCP_MODELS)
    env.STATEPROVE_MCP_MODELS = process.env.STATEPROVE_MCP_MODELS;
  const child = spawnSync(process.execPath, ['--max-old-space-size=256', __filename], {
    input:JSON.stringify({req,lang}), encoding:'utf8', shell:false, env,
    timeout:35000, killSignal:'SIGKILL', maxBuffer:MAX_OUTPUT,
  });
  if (child.error || child.status !== 0) {
    return rpcError(req.id,-32001,'Tool failed or exceeded its time or output limit');
  }
  return JSON.parse(child.stdout);
}

if (require.main === module) {
  const {req,lang} = JSON.parse(require('node:fs').readFileSync(0,'utf8'));
  process.stdout.write(JSON.stringify(handleRequest(req,lang)));
}

async function serve(lang) {
  const session = createMcpSession(lang, isolatedTool);
  const buffer = Buffer.alloc(MAX_INPUT);
  let used = 0;
  async function reply(res) {
    if (!res) return;
    let line = JSON.stringify(res);
    if (Buffer.byteLength(line) > MAX_OUTPUT) line = JSON.stringify(rpcError(null,-32001,'Response too large'));
    if (!process.stdout.write(line+'\n')) await once(process.stdout,'drain');
  }
  async function dispatch() {
    const line = buffer.toString('utf8',0,used).trim();
    used = 0;
    if (!line) return;
    let req;
    try { req = JSON.parse(line); }
    catch { return reply(rpcError(null,-32700,'Parse error')); }
    try { await reply(session.handleMessage(req)); }
    catch { if (req?.id !== undefined) await reply(rpcError(req.id,-32603,'Request failed')); }
  }
  try {
    for await (const chunk of process.stdin) {
      let offset = 0;
      while (offset < chunk.length) {
        const newline = chunk.indexOf(10,offset);
        const end = newline === -1 ? chunk.length : newline;
        if (used + end - offset > MAX_INPUT) {
          await reply(rpcError(null,-32001,'Request exceeds 1 MiB. Reconnect to continue.'));
          return;
        }
        used += chunk.copy(buffer,used,offset,end);
        offset = end + 1;
        if (newline !== -1) await dispatch();
      }
    }
    if (used) await dispatch();
  } finally { session.close(); }
}

function startMcpServer(lang) {
  serve(lang).catch(() => { process.exitCode = 1; });
}

module.exports = { startMcpServer, createMcpSession, handleRequest, TOOLS };

function reviewDpp({source,timeoutMs=3000}) {
  if (source === undefined) return {
    next:'EDIT_SPEC', guidance:'Define an invariant and the effect of repeated events. Replace the sample assumptions before proving.',
    source:`language dpp 1.0;
model Payment {
  var charges: int = 0;
  event CONFIRM;
  initial Waiting;
  state Waiting { invariant charges == 0; }
  state Paid { invariant charges == 1; }
  transition Pay from Waiting on CONFIRM external to Paid priority normal { action { charges = 1; } }
  transition Duplicate from Paid on CONFIRM internal priority normal { action { charges = 1; } }
}`
  };
  if (typeof source !== 'string' || !Number.isInteger(timeoutMs) || timeoutMs < 1 || timeoutMs > 30000)
    throw new Error('Expected DPP source and timeoutMs in 1..30000');
  const check = dpp.diagnoseDpp(source);
  if (!check.ok) return {next:'REVIEW_EDITS',diagnostics:check.diagnostics,
    preview:dpp.fixDpp(source,{all:false})};
  const proof = dpp.proveDpp(source,{timeoutMs});
  const certificate = require('./certificate-status.cjs').certificateStatus(proof);
  if (proof.result === 'FAILS') return {next:'REVIEW_TRACE',proof,
    explanation:require('./explain.cjs').explain(source,proof),
    nodeTest:require('./node-regression.cjs').nodeRegression(proof)};
  const complete = proof.result==='PROVED' && proof.overflow?.result==='NONE' && certificate.verified;
  return {next:complete?'REVIEW_ASSUMPTIONS':'INVESTIGATE',proof,certificate};
}
