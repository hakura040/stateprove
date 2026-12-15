'use strict';
// Read-only preflight. Never change repository visibility, spending or permissions.
const {spawnSync} = require('node:child_process');

function check(repo, read) {
  if (!/^[a-zA-Z0-9-]+\/[a-zA-Z0-9][a-zA-Z0-9._-]*$/.test(repo)) throw Error('Expected owner/repository');
  const checks = [];
  function inspect(label, endpoint, predicate) {
    try {
      const data = read('repos/'+repo+'/'+endpoint);
      checks.push([label,predicate(data) ? 'PASS' : 'REVIEW']);
      return data;
    } catch {
      checks.push([label,'UNKNOWN']);
    }
  }
  const branch = inspect('main protection','branches/main',b=>b.protected===true);
  inspect('private vulnerability reporting','private-vulnerability-reporting',r=>r.enabled===true);
  inspect('default workflow permissions','actions/permissions/workflow',
    r=>r.default_workflow_permissions==='read' && r.can_approve_pull_request_reviews===false);
  if (branch?.commit?.sha) {
    inspect('CI on current main','actions/workflows/ci.yml/runs?branch=main&event=push&per_page=1',
      r=>r.workflow_runs[0]?.head_sha===branch.commit.sha && r.workflow_runs[0].conclusion==='success');
  } else checks.push(['CI on current main','UNKNOWN']);
  return checks;
}

if (require.main === module) {
  const checks = check(process.argv[2], endpoint=>{
    const result = spawnSync('gh',['api',endpoint],{encoding:'utf8',timeout:20000});
    if (result.status!==0) throw Error('GitHub API unavailable');
    return JSON.parse(result.stdout);
  });
  for (const [label,status] of checks) console.log(status,label);
  if (checks.some(([,status])=>status!=='PASS')) process.exitCode=1;
}
module.exports = {check};
