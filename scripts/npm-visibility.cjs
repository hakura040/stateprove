'use strict';

const { setTimeout: sleep } = require('node:timers/promises');

// A missing version is the only response that can authorize a new publish.
// Network errors and invalid metadata must never be treated as absence.
async function published(pkg, version, { request = fetch, timeout = 15000 } = {}) {
  const url = 'https://registry.npmjs.org/' + pkg.name.replace('/', '%2f');
  const response = await request(url, { signal: AbortSignal.timeout(timeout) });
  if (!response.ok) {
    await response.body?.cancel();
    if (response.status === 404) return false;
    throw Object.assign(Error(pkg.name + ' registry HTTP ' + response.status), { status: response.status });
  }
  const { versions } = await response.json();
  if (!versions || typeof versions !== 'object' || Array.isArray(versions))
    throw Error('Invalid registry metadata for ' + pkg.name);
  if (!Object.hasOwn(versions, version)) return false;
  if (!pkg.integrity || versions[version]?.dist?.integrity !== pkg.integrity)
    throw Error('Different archive already published for ' + pkg.name);
  return true;
}

// Poll only registry reads. All packages share one deadline inside the 15-minute job.
async function waitForPublished(archives, version, {
  request = fetch, now = () => performance.now(), pause = sleep, log = console.log
} = {}) {
  const deadline = now() + 600000;
  const pending = new Set(archives);
  const remaining = () => Math.max(0, Math.ceil(deadline - now()));
  while (pending.size && remaining()) {
    for (const pkg of pending) {
      const timeout = Math.min(15000, remaining());
      if (!timeout) break;
      try {
        if (await published(pkg, version, { request, timeout })) pending.delete(pkg);
      } catch (error) {
        if (![408, 429, 500, 502, 503, 504].includes(error.status) &&
            error.name !== 'TimeoutError' && !(error instanceof TypeError && error.cause)) throw error;
        log('Temporary registry error for ' + pkg.name + ': ' + error.message);
      }
    }
    if (pending.size) {
      log('Awaiting npm ' + version + ' (' + Math.ceil(remaining()/1000) + 's left): ' +
          [...pending].map(pkg => pkg.name).join(', '));
      await pause(Math.min(15000, remaining()));
    }
  }
  if (pending.size) throw Error('Visibility timeout after 10 minutes for ' +
    [...pending].map(pkg => pkg.name + '@' + version).join(', ') +
    '. Check npm and retry the same commit and version.');
}

module.exports = { published, waitForPublished };
