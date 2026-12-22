'use strict';
// Load a trusted JS or TS machine for the default command. Node 22.18 and
// later read TypeScript themselves. The package supports Node 20, where a
// plain require parses the types as JavaScript and reports a syntax error,
// so earlier versions translate with the TypeScript package instead.
const fs = require('node:fs');
const Module = require('node:module');

function loadModel(file, { native = Boolean(process.features.typescript), compiler = () => require('typescript') } = {}) {
  if (!/\.m?ts$/.test(file) || native) return require(file);
  let ts;
  try { ts = compiler(); } catch (e) {
    if (e?.code !== 'MODULE_NOT_FOUND') throw e;
    throw new Error('Reading a .ts model on Node ' + process.versions.node + ' needs the typescript package (npm install --save-dev typescript) or Node 22.18 or later');
  }
  const extensions = ['.ts', '.mts'], saved = extensions.map(e => Module._extensions[e]);
  // Relative .ts imports go through the same translation during this load.
  const translate = (mod, name) => mod._compile(ts.transpileModule(fs.readFileSync(name, 'utf8'), {
    fileName: name.replace(/\.mts$/, '.ts'),
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS, esModuleInterop: true },
  }).outputText, name);
  for (const e of extensions) Module._extensions[e] = translate;
  try { return require(file); } finally {
    extensions.forEach((e, i) => { if (saved[i]) Module._extensions[e] = saved[i]; else delete Module._extensions[e]; });
  }
}
module.exports = { loadModel };
