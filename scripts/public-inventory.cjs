'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const {execFileSync} = require('node:child_process');

function inventory(files) {
  const hash = crypto.createHash('sha256');
  for (const file of files.filter(f => /\.dpp$/i.test(f)).sort()) {
    hash.update(file+'\0').update(fs.readFileSync(file,'utf8').replace(/\r\n/g,'\n')).update('\0');
  }
  return hash.digest('hex');
}

function review(file, text) {
  const internal = /design\/(?:handover|proposals)\/|math\/(?:OPEN_PROBLEMS|ASSIGNMENTS)\.md|tests\/fixtures\/|\bR3-\d+|the user:\s*「|the user(?:'s approval)? 20\d\d-|\bPPT-VScode\b|\bEma\b/i;
  if (internal.test(text) || /\b[A-Z0-9._%+-]+@gmail\.com\b/i.test(text)) throw Error('Review private references in '+file);
}

function history() {
  const git = (...args) => execFileSync('git',args,{encoding:'utf8'}).trim();
  if (git('rev-parse','--is-shallow-repository') !== 'false') throw Error('Full history required');
  const log = git('log','HEAD','--format=%H %ae %ce');
  for (const row of log.split('\n')) {
    const [sha, ...emails] = row.split(' ');
    if (emails.some(e=>!/@(?:users\.noreply\.github\.com|github\.com)$/i.test(e))) {
      throw Error('Review commit identity '+sha);
    }
  }
  if (git('rev-list','--count','HEAD') !== '1') throw Error('Expected a single initial publication commit');
}
module.exports = {inventory,review,history};
if (require.main === module) history();
