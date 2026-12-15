'use strict';
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const { execFileSync } = require('node:child_process');
const { createHash } = require('node:crypto');

const registry = 'https://registry.npmjs.org/';
const order = ['smt', 'core', 'dpp', 'xstate', 'cli'];
const mode = process.argv[2] || 'dry-run';
const version = process.argv[3];
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'stateprove-release-'));
function npm(args, cwd = dir) {
  return execFileSync('npm', args, { cwd, encoding: 'utf8', stdio: ['ignore','pipe','inherit'] });
}

async function check(pkg) {
  const response = await fetch(registry + pkg.name.replace('/', '%2f'), {signal: AbortSignal.timeout(15000)});
  if (response.status === 404) return false;
  if (!response.ok) throw Error(pkg.name + ' registry HTTP ' + response.status);
  const metadata = await response.json();
  const existing = metadata.versions?.[version];
  if (existing && existing.dist.integrity !== pkg.integrity)
    throw Error('Different archive already published for ' + pkg.name);
  return Boolean(existing);
}

async function run() {
  if (!['dry-run','bootstrap','oidc'].includes(mode) || !/^\d+\.\d+\.\d+$/.test(version || ''))
    throw Error('Specify a release mode and stable version');
  if (mode !== 'dry-run' && (process.env.GITHUB_REPOSITORY !== 'hakura040/stateprove' ||
      process.env.GITHUB_REF !== 'refs/heads/main' || process.env.GITHUB_EVENT_NAME !== 'workflow_dispatch'))
    throw Error('Publish only via manual dispatch on main');
  if (mode === 'bootstrap' && !process.env.NODE_AUTH_TOKEN)
    throw Error('Missing NPM_TOKEN Actions secret');
  const archives = JSON.parse(npm(['pack','--workspaces','--ignore-scripts','--json','--pack-destination',dir], process.cwd()));
  if (archives.length !== order.length) throw Error('Unexpected workspace count');
  const pending = [];
  for (const name of order) {
    const pkg = archives.find(p => p.name === '@stateprove/' + name);
    if (!pkg || pkg.version !== version || pkg.filename !== 'stateprove-' + name + '-' + version + '.tgz')
      throw Error('Unexpected package or version: ' + name);
    const bytes = fs.readFileSync(path.join(dir,pkg.filename));
    if ('sha512-' + createHash('sha512').update(bytes).digest('base64') !== pkg.integrity)
      throw Error('Invalid archive: ' + name);
    console.log(pkg.name, pkg.version, pkg.integrity);
    if (!await check(pkg)) pending.push(pkg);
    else console.log('Already published with identical integrity');
  }
  const digest = createHash('sha256').update(archives.map(p => p.integrity).sort().join('\n')).digest('hex');
  if (mode === 'dry-run' && process.env.GITHUB_OUTPUT)
    fs.appendFileSync(process.env.GITHUB_OUTPUT, 'digest=' + digest + '\n');
  if (mode !== 'dry-run' && digest !== process.env.EXPECTED_DIGEST)
    throw Error('Archives differ from the dry run');
  for (const pkg of pending) {
    const args = ['publish', './' + pkg.filename, '--registry',registry,'--access','public','--ignore-scripts'];
    if (mode === 'dry-run') args.push('--dry-run');
    else args.push('--provenance');
    console.log(npm(args));
  }
  if (mode === 'dry-run') return;
  for (const pkg of archives) {
    for (let i = 0; !await check(pkg); i++) {
      if (i >= 12) throw Error('Not yet visible: ' + pkg.name);
      await new Promise(resolve => setTimeout(resolve,5000));
    }
  }
}
run().finally(() => fs.rmSync(dir,{recursive:true,force:true})).catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
