#!/usr/bin/env node
'use strict';
const {execFileSync}=require('node:child_process');
const path=require('node:path');
const fs=require('node:fs');
function git(...args) {
  return execFileSync('git',args,{encoding:'utf8',stdio:['ignore','pipe','pipe']}).trim();
}
function safe(address) {
  return /^(?:[a-z0-9+._-]+@users\.noreply\.github\.com|noreply@github\.com)$/i.test(address);
}
function requireSafe(line) {
  if (!safe(line.match(/<([^<>]+)>/)?.[1] || '')) throw Error('unsafe identity');
}
function inspect(range) {
  for (const id of git('rev-list',range).split('\n').filter(Boolean)) {
    const raw=git('cat-file','commit',id);
    const head=raw.split('\n\n')[0].split('\n');
    for (const role of ['author ','committer ']) requireSafe(head.find(s=>s.startsWith(role)) || '');
    for (const m of raw.matchAll(/<([^<>\s]+@[^<>\s]+)>/g)) if (!safe(m[1])) throw Error('email in message');
    // an address written without < > is one too (before: only <...> was read, so a bare address in a message passed)
    for (const m of raw.matchAll(/[A-Za-z0-9+._%-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}/g)) if (!safe(m[0])) throw Error('email in message');
  }
}
try {
  for (const role of ['AUTHOR','COMMITTER']) requireSafe(git('var','GIT_'+role+'_IDENT'));
  if (path.basename(process.argv[1])==='pre-push') {
    for (const row of fs.readFileSync(0,'utf8').trim().split('\n').filter(Boolean)) {
      const [,local,,remote]=row.split(' ');
      if (/^0+$/.test(local)) continue;
      if (git('cat-file','-t',local)==='tag')
        requireSafe(git('cat-file','tag',local).split('\n').find(x=>x.startsWith('tagger ')) || '');
      inspect(/^0+$/.test(remote)?local:remote+'..'+local);
    }
  } else if (process.argv[2]) inspect(process.argv[2]);
} catch {
  console.error('Commit email check failed. Verify the GitHub noreply identity and outgoing history privately.');
  process.exitCode=1;
}
