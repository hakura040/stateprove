'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { published, waitForPublished } = require('../scripts/npm-visibility.cjs');

const a = { name: '@stateprove/core', integrity: 'sha512-a' };
const b = { name: '@stateprove/cli', integrity: 'sha512-b' };
const version = '1.2.3';
const visible = pkg => Response.json({ versions: { [version]: { dist: pkg } } });
const absent = () => Response.json({ versions: {} });
function clock(request) {
  let elapsed = 0;
  return { request, now: () => elapsed, pause: async ms => { elapsed += ms; }, log() {} };
}

test('late registry propagation only rechecks missing packages', async () => {
  let core = 0;
  const opts = clock(async url => {
    if (url.endsWith('%2fcore')) { core++; return visible(a); }
    return opts.now() >= 180000 ? visible(b) : absent();
  });
  await waitForPublished([a,b], version, opts);
  assert.equal(core, 1);
  assert.equal(opts.now(), 180000);
});

test('all outstanding packages share one ten-minute deadline', async () => {
  const opts = clock(() => new Response(null, { status: 404 }));
  await assert.rejects(waitForPublished([a,b], version, opts), /core@1\.2\.3.*cli@1\.2\.3/);
  assert.equal(opts.now(), 600000);
});

test('transient errors only retry during visibility checks', async () => {
  const fail = () => new Response(null, { status: 503 });
  await assert.rejects(published(a, version, {request: fail}), /503/);
  const replies = [fail, () => new Response(null,{status:429}),
    () => { throw new DOMException('slow','TimeoutError'); },
    () => { throw new TypeError('fetch failed',{cause:Error('reset')}); }, () => visible(a)];
  const opts = clock(() => replies.shift()());
  await waitForPublished([a], version, opts);
  assert.equal(opts.now(), 60000);
});

test('conflicts, malformed metadata and permission errors fail immediately', async () => {
  for (const [request, reason] of [
    [() => visible(b), /Different archive/],
    [() => Response.json({}), /Invalid registry/],
    [() => new Response(null,{status:403}), /403/]
  ]) {
    const opts = clock(request);
    await assert.rejects(waitForPublished([a], version, opts), reason);
    assert.equal(opts.now(), 0);
  }
});
