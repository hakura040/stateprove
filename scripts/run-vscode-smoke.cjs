'use strict';
// Local VS Code binary only. No extensions or credentials from the user's profile.
const {spawnSync} = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const root = path.resolve(__dirname,'..');
const exe = process.env.STATEPROVE_CODE;
if (!exe || !path.isAbsolute(exe) || !fs.statSync(exe).isFile()) {
  throw new Error('Set STATEPROVE_CODE to the absolute path of the VS Code executable.');
}
function check(mode) {
  const temp = fs.mkdtempSync(path.join(os.tmpdir(),'stateprove-editor-'));
  try {
    const env = {};
    for (const key of ['PATH','SystemRoot','TEMP','TMP','TMPDIR','LANG','DISPLAY','XAUTHORITY',
      'WAYLAND_DISPLAY','XDG_RUNTIME_DIR','USERPROFILE','HOME','LOCALAPPDATA','APPDATA']) {
      if (process.env[key]) env[key] = process.env[key];
    }
    env.STATEPROVE_TEST_MODE = mode;
    env.STATEPROVE_TEST_RESULT = path.join(temp,'smoke-passed');
    const result = spawnSync(exe, [
      ...(mode === 'trusted' ? ['--disable-workspace-trust'] : []),
      '--locale=en','--disable-gpu','--disable-telemetry','--disable-updates','--disable-extensions',
      '--user-data-dir='+path.join(temp,'profile'),'--extensions-dir='+path.join(temp,'extensions'),
      '--extensionDevelopmentPath='+path.join(root,'editors/vscode-stateprove'),
      '--extensionTestsPath='+path.join(root,'scripts/vscode-smoke.cjs'),root,
    ], {env,cwd:root,stdio:'inherit',timeout:120000,shell:false});
    if (result.error) throw result.error;
    if (result.status !== 0 || !fs.existsSync(env.STATEPROVE_TEST_RESULT)) {
      throw new Error('VS Code extension test failed in '+mode+' mode');
    }
  } finally {
    fs.rmSync(temp,{recursive:true,force:true,maxRetries:4,retryDelay:250});
  }
}
check('restricted');
check('trusted');
