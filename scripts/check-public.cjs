'use strict';
const {execFileSync}=require('node:child_process');
const fs=require('node:fs');
if (!fs.existsSync('.git')) throw Error('Run check:public from the root of a Git checkout. For a ZIP download use npm run ci.');
const files=execFileSync('git',['ls-files','-z'],{encoding:'utf8'}).split('\0').filter(Boolean);
const denied=/hakura040[/:](?:sml\b|stateprove-(?:dev|oss)\b)|github_pat_[a-z0-9_]+|gh[pousr]_[a-z0-9]{30,}|-----BEGIN [A-Z ]*PRIVATE KEY-----/i;
const research = new Set([
  "research/lean/ParallelCertificate.lean",
  "research/lean/README.md",
  "research/lean/SML_B_Gap_Order.lean",
  "research/lean/SML_B_Prune_Anchor.lean",
  "research/lean/SML_B_Prune_Size.lean",
  "research/lean/SML_Binary64_vs_Reals.lean",
  "research/lean/SML_C_BuildTimed_Split.lean",
  "research/lean/SML_C_Houdini.lean",
  "research/lean/SML_C_IC3ia_Lean_Bridge.lean",
  "research/lean/SML_C_MBP_LIA.lean",
  "research/lean/SML_C_Obs_Pruning.lean",
  "research/lean/SML_Compositional_Reachability.lean",
  "research/lean/SML_Five_Verification_Theorems.lean",
  "research/lean/SML_Linear_Proof_Checker.lean",
  "research/lean/SML_Multi_Counter_Abstraction.lean",
  "research/lean/SML_Orbit_Quotient.lean",
  "research/lean/SML_Parameterized_Cutoff_Theorem.lean",
  "research/lean/SML_Real_Equality.lean",
  "research/lean/SML_Rup_Soundness.lean",
  "research/lean/SML_SMT_Certificate.lean",
  "research/lean/SML_Transition_Open_Problem_Fragments.lean",
  "research/lean/check.sh",
  "research/lean/implementation.md",
  "research/lean/smt-proof-boundaries.cjs"
]);
for(const file of files){
  const approved = /^design\/sml\/(?:shared\/(?:README\.md|(?:CdclLoop|ComposeRun|ConcreteFirst|Ic3Loop|McpSession|ProvePortfolio|ProveRun|ProveWorker)\.dpp)|reports\/(?:coverage\.json|Delivery(?:Backtrack|Binding|Plan)\.md|README\.md|CliBatchRun\.md|ReportReview\.md|WorkerPortfolio\.md|VsCode(?:Preview|LiveCheck|Verify)\.md)|README\.md|RUNTIME\.md|DIAGRAMS\.md|model\/\w+\.(?:dpp|contracts\.json|io-manifest\.json)|requirements\/[a-z-]+\.md|tests\/[\w.-]+\.json|tools\/build-machines\.cjs)$/.test(file);
  if(fs.lstatSync(file).isSymbolicLink() || (!approved && /^design\//i.test(file)) || (file.startsWith("research/") && !research.has(file)) || /^(HANDOVER\.md|\.env)/i.test(file)
    || denied.test(fs.readFileSync(file,'utf8'))) throw Error('Review before publishing '+file);
}

const {inventory, review} = require('./public-inventory.cjs');
for (const file of files) review(file, fs.readFileSync(file,'utf8'));
const digest = inventory(files);
if (digest !== 'cfa0f204d0899ae34f737a186e8a221436cc0c8c413b199f54b6b43c56fcd329') throw Error('Review DPP sources before updating inventory to '+digest);
console.log('Reviewed '+files.length+' tracked files and verified DPP inventory');
