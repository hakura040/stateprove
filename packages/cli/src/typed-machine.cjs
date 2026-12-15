'use strict';
const path = require('node:path');
const { createRequire } = require('node:module');
const { compileFunction } = require('node:vm');

function projectOptions(file, ts) {
  const config = ts.findConfigFile(path.dirname(file), ts.sys.fileExists);
  let settings = {};
  if (config) {
    const source = ts.readConfigFile(config, ts.sys.readFile);
    if (source.error) throw new Error(ts.flattenDiagnosticMessageText(source.error.messageText, '\n'));
    const parsed = ts.parseJsonConfigFileContent(source.config, ts.sys, path.dirname(config), {}, config);
    const errors = parsed.errors.filter(e => e.code !== 18003);
    if (errors.length) throw new Error(ts.formatDiagnostics(errors, ts.createCompilerHost({})));
    settings = parsed.options;
  }
  return {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    esModuleInterop: true, types: [], ...settings,
    moduleResolution: settings.moduleResolution ?? (settings.module === ts.ModuleKind.NodeNext
      ? ts.ModuleResolutionKind.NodeNext : settings.module === ts.ModuleKind.Node16
        ? ts.ModuleResolutionKind.Node16 : ts.ModuleResolutionKind.Node10),
    strict: true, strictNullChecks: true, skipLibCheck: true, noEmit: true,
    composite: false, incremental: false, tsBuildInfoFile: undefined,
  };
}

// Type-check the entry and its imports using project resolution. Execute only
// after the generated JSON companion has also passed the compiler.
function loadTypedMachine(file, events, inferred) {
  const ts = require('typescript');
  const norm = p => path.resolve(p).replace(/\\/g, '/');
  const normFile = norm(file);
  const options = projectOptions(file, ts);
  const host = ts.createCompilerHost(options);
  const check = normFile + '.stateprove' + path.extname(file);
  const name = './' + path.basename(file).replace(/\.mts$/, '.mjs').replace(/\.ts$/, '.js');
  const text = [
    'import machine from ' + JSON.stringify(name) + ';',
    'import type { EventFrom, ContextFrom } from "xstate";',
    'export type Events = EventFrom<typeof machine>;',
    'export type Context = ContextFrom<typeof machine>;',
    'type Wire<T> = T extends string ? `${T}` : T extends object ? { [P in keyof T]: Wire<T[P]> } : T;',
    'export const events: Wire<Events>[] = ' + JSON.stringify(inferred ? [] : events) + ';',
  ].join('\n');
  const read = host.readFile.bind(host);
  const exists = host.fileExists.bind(host);
  host.fileExists = filename => norm(filename) === check ? true : exists(filename);
  host.readFile = filename => norm(filename) === check ? text : read(filename);
  const program = ts.createProgram([normFile, check], options, host);
  const errors = ts.getPreEmitDiagnostics(program);
  if (errors.length) throw new Error(ts.formatDiagnostics(errors.slice(0, 8), host));
  if (inferred) {
    Object.assign(inferred, require('./infer.cjs').infer(program, check, normFile, ts));
    return loadTypedMachine(file, inferred.events);
  }
  const cache = new Map();
  function run(filename) {
    const key = norm(filename);
    if (cache.has(key)) return cache.get(key).exports;
    const source = program.getSourceFile(filename) || program.getSourceFile(key);
    if (!source || source.isDeclarationFile) throw new Error('Missing runtime module: ' + filename);
    const js = ts.transpileModule(source.text, {
      fileName: filename.replace(/\.mts$/, '.ts'),
      compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS,
        esModuleInterop: true, jsx: options.jsx },
    }).outputText;
    const mod = { exports: {} };
    cache.set(key, mod);
    const native = createRequire(filename);
    const local = id => {
      const dependency = ts.resolveModuleName(id, filename, options, host).resolvedModule;
      if (dependency && !dependency.isExternalLibraryImport &&
          /\.m?ts$/.test(dependency.resolvedFileName) && !/\.d\.m?ts$/.test(dependency.resolvedFileName)) {
        return run(dependency.resolvedFileName);
      }
      return native(id);
    };
    compileFunction(js, ['exports','require','module','__filename','__dirname'],
      { filename })(mod.exports, local, mod, filename, path.dirname(filename));
    return mod.exports;
  }
  return run(normFile).default;
}
module.exports = { loadTypedMachine };
