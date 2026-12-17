'use strict';
const path = require('node:path');

const tools = [
  {
    name: 'prove_xstate_v6',
    description: 'Symbolically check supported XState v6 TypeScript text without executing it. Export machine and invariant. Use check_xstate for trusted actor replay.',
    inputSchema: {
      type:'object', additionalProperties:false, required:['typescript'],
      properties:{
        eventParameters:require('./mcp-repair.cjs').eventParameters,
        typescript:{type:'string', minLength:1, description:'TypeScript source using createMachine from xstate-v6'},
        timeoutMs:{type:'integer', minimum:1, maximum:30000, description:'Proof timeout in milliseconds (default 5000)'}
      }
    }
  },
  {
    name:'check_xstate',
    description:'Run the CLI XState check on a server-registered model ID. CJS explores v5/v6, JSON proves v5, TypeScript proves v6. Trusted models may have side effects.',
    inputSchema:{
      type:'object', additionalProperties:false, required:['modelId'],
      properties:{
        modelId:{type:'string', pattern:'^[A-Za-z][A-Za-z0-9_-]{0,63}$', description:'Server-defined ID, never a path'},
        actor:{type:'boolean', description:'Replay a violation on a live actor if authorized (default false)'}
      }
    }
  }
];

function proveText(args) {
  const {typescript,timeoutMs=5000} = args;
  if (Object.keys(args).some(k=>!['typescript','timeoutMs','eventParameters'].includes(k)) ||
      typeof typescript!=='string' || !typescript.trim() ||
      !Number.isSafeInteger(timeoutMs) || timeoutMs<1 || timeoutMs>30000)
    throw Error('Expected TypeScript text and optional timeoutMs in 1..30000');
  const report = require('./typescript.cjs').analyzeSource(typescript,{timeoutMs,eventParameters:args.eventParameters});
  return {...report,analysis:'symbolic'};
}

function checkRegistered(args,lang) {
  const {modelId,actor=false} = args;
  if (Object.keys(args).some(k=>!['modelId','actor'].includes(k)) ||
      typeof modelId!=='string' || !/^[A-Za-z][A-Za-z0-9_-]{0,63}$/.test(modelId) ||
      typeof actor!=='boolean') throw Error('Expected a registered modelId and optional boolean actor');
  let models;
  try { models = JSON.parse(process.env.STATEPROVE_MCP_MODELS || '{}'); }
  catch { throw Error('Invalid STATEPROVE_MCP_MODELS'); }
  if (!models || !Object.hasOwn(models,modelId)) throw Error('Model not registered in STATEPROVE_MCP_MODELS');
  const entry = models[modelId];
  const file = entry?.file;
  if (typeof file!=='string' || !path.isAbsolute(file) || !/\.(cjs|json|ts|ts\.txt)$/.test(file))
    throw Error('Invalid registered model');
  if (actor && (entry.allowActor!==true || file.endsWith('.json'))) throw Error('Actor replay not enabled for this model');
  const argv = [file];
  if (!file.endsWith('.cjs')) argv.push('--prove');
  if (actor) argv.push('--actor');
  let output = '';
  const io = {stdout:{write:s=>{output+=s;}},stderr:{write:()=>{}}};
  require('./xstate-command.cjs').runXState(argv,io,{ja:lang==='ja',explicitReplay:true});
  const report = JSON.parse(output);
  if (report.code==='PROJECT_ERROR') throw Error('Registered model failed to load or run');
  return report;
}

module.exports = {tools,proveText,checkRegistered};
