'use strict';
function parseArgs(argv) {
  const opts = {
    file: null,
    extraFiles: [],
    version: false,
    timeoutMs: 120000,
    depth: 30,
    solver: 'own',
    skipOverflow: false,
    property: null,
    json: false,
    jsonTrace: false,
    sarif: false,
    junit: false,
    emitVitest: false,
    toMermaid: false,
    toXstate: false,
    toSvg: false,
    fromMermaid: false,
    fromScxml: false,
    fmt: false,
    check: false,
    fix: false,
    all: false,
    write: false,
    stdin: false,
    unknownFlags: [],
    toDpp: false,
    abstractEffects: false,
    escalateZ3: false,
    exportChc: false,
    exportSmt2: false,
    verifyCert: false,
    leanGen: false,
    emitLean: false,
    certifyLean: false,
    leanOut: null,
    leanBin: process.env.STATEPROVE_LEAN || process.env.SML_LEAN || 'lean',
    ablation: null,
    mcp: false,
    badValues: [],
    help: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (['--solver','--ablation','--lean-bin','--lean-out'].includes(a) &&
        (!argv[i+1]?.trim() || argv[i+1].startsWith('-'))) {
      opts.badValues.push(a+' requires a value');
      continue;
    }
    if (a === '-h' || a === '--help') opts.help = true;
    else if (a === '-v' || a === '--version') opts.version = true;
    else if (a === '--mcp') opts.mcp = true;
    else if (a === '--json') opts.json = true;
    else if (a === '--json-trace') opts.jsonTrace = true;
    else if (a === '--sarif') opts.sarif = true;
    else if (a === '--junit') opts.junit = true;
    else if (a === '--emit-node-test') opts.emitNodeTest = true;
    else if (a === '--emit-vitest') opts.emitVitest = true;
    else if (a === '--to-mermaid') opts.toMermaid = true;
    else if (a === '--to-xstate') opts.toXstate = true;
    else if (a === '--to-svg') opts.toSvg = true;
    else if (a === '--from-mermaid') opts.fromMermaid = true;
    else if (a === '--from-scxml') opts.fromScxml = true;
    else if (a === '--write' || a === '-w') opts.write = true;
    else if (a === '--stdin') opts.stdin = true;
    else if (a === '--all') opts.all = true;
    else if (a === 'fmt' && !opts.file && !opts.fmt && !opts.check && !opts.fix) opts.fmt = true; // the first word that is not an option (before: only argv[0], so --write fmt a.dpp took fmt as the file)
    else if (a === 'verify' && !opts.file) opts.verifyTyped = true;
    else if (a === 'check' && !opts.file && !opts.fmt && !opts.check && !opts.fix) opts.check = true; // the first word that is not an option (before: only argv[0], so --write fmt a.dpp took fmt as the file)
    else if (a === 'fix' && !opts.file && !opts.fmt && !opts.check && !opts.fix) opts.fix = true; // the first word that is not an option (before: only argv[0], so --write fmt a.dpp took fmt as the file)
    else if (a === '--to-dpp') opts.toDpp = true;
    else if (a === '--trace-bundle') opts.traceBundle = true;
    else if (a === '--trace-html') opts.traceHtml = true;
    else if (a === '--actor-system') opts.actorSystem = true;
    else if (a === '--explore') {
      if (!argv[i + 1] || argv[i + 1].startsWith('-')) opts.badValues.push('--explore requires a JSON file');
      else opts.explore = argv[++i];
    }
    else if (a === '--abstract') opts.abstractEffects = true;
    else if (a === '--escalate-z3') opts.escalateZ3 = true;
    else if (a === '--export-chc') opts.exportChc = true;
    else if (a === '--export-smt2') opts.exportSmt2 = true;
    else if (a === '--explain') opts.explain = true;
    else if (a === '--strict-ci') opts.strictCi = true;
    else if (a === '--verify-cert') opts.verifyCert = true;
    else if (a === '--lean-gen') opts.leanGen = true;
    else if (a === '--emit-lean') opts.emitLean = true;
    else if (a === '--certify-lean') opts.certifyLean = true;
    else if (a === '--skip-overflow') opts.skipOverflow = true;
    else if (a === '--lean-out') opts.leanOut = argv[++i];
    else if (a === '--lean-bin') opts.leanBin = argv[++i];
    // a number is required (before: --timeout without a value, or --timeout abc, gave NaN without a word)
    else if (a === '--timeout' || a === '--depth') {
      const v = argv[i + 1];
      // --timeout also takes a unit (8s, 2min, 500ms). A bare number stays in milliseconds.
      const unit = a === '--timeout' && typeof v === 'string' ? /^(\d+(?:\.\d+)?)(ms|s|min)$/.exec(v) : null;
      const n = v === undefined || v.startsWith('--') ? NaN : unit ? Number(unit[1]) * { ms: 1, s: 1000, min: 60000 }[unit[2]] : Number(v);
      if (!Number.isFinite(n) || n <= 0 || (a === '--depth' && !Number.isInteger(n))) opts.badValues.push(`${a} needs a positive number${a === '--depth' ? ' (an integer)' : ' (milliseconds, or with a unit: 500ms, 8s, 2min)'}, got ${v === undefined ? 'nothing' : JSON.stringify(v)}`);
      else i++;
      if (a === '--timeout') opts.timeoutMs = n; else opts.depth = n;
    }
    else if (a === '--solver') opts.solver = argv[++i];
    else if (a === '--property') {
      if (opts.property!=null || !argv[i+1]?.trim() || argv[i+1].startsWith('--')) opts.badValues.push('Expected one --property <expression>');
      else opts.property = argv[++i];
    }
    else if (a === '--ablation') {
      const flags = String(argv[++i] || '').split(',').map((x) => x.trim());
      if (flags.some(f=>!['no-ice','no-widen','no-interp','no-accel'].includes(f)))
        opts.badValues.push('Invalid --ablation flag');
      opts.ablation = {
        ice: !flags.includes('no-ice'),
        widening: !flags.includes('no-widen'),
        interpolation: !flags.includes('no-interp'),
        accel: !flags.includes('no-accel'),
      };
    } else if (a.startsWith('-')) {
      opts.unknownFlags.push(a);
    } else if (!opts.file) {
      opts.file = a;
    } else {
      opts.extraFiles.push(a);
    }
  }
  validateOptions(opts,argv);
  return opts;
}

function validateOptions(opts,argv) {
  const modes = [opts.leanGen,opts.emitLean,opts.certifyLean,opts.exportChc,opts.exportSmt2,
    opts.toDpp,opts.toXstate,opts.toMermaid,opts.toSvg,opts.check,opts.fmt,opts.fix,
    opts.emitNodeTest,opts.emitVitest].filter(Boolean);
  if (modes.length>1) opts.badValues.push('Choose one operation');
  if ([opts.json,opts.jsonTrace,opts.sarif,opts.junit].filter(Boolean).length>1)
    opts.badValues.push('Choose one report format');
  if (!['own','z3'].includes(opts.solver)) opts.badValues.push('Expected --solver own or z3');
  if (opts.leanOut && (!(opts.leanGen||opts.emitLean||opts.certifyLean)||opts.extraFiles.length))
    opts.badValues.push('--lean-out requires one Lean operation and one model');
  if (argv.includes('--lean-bin') && !opts.certifyLean) opts.badValues.push('--lean-bin requires --certify-lean');
  if (opts.property && (modes.length || opts.ablation || argv.includes('--solver') || opts.skipOverflow || opts.escalateZ3))
    opts.badValues.push('Unsupported option with --property');
  if (opts.ablation && (modes.length || opts.verifyTyped || opts.explore || opts.solver!=='own'))
    opts.badValues.push('--ablation requires the built-in static solver');
}

module.exports = { parseArgs };
