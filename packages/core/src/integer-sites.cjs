'use strict';
// Local arithmetic thresholds, not reachability claims. Keep exact values as strings.
function integerSites(model, overflow) {
  const pending = new Set(overflow.notShownInTime?.integers || []);
  const sites = [];
  const limit = BigInt(Number.MAX_SAFE_INTEGER);
  function visit(node, owner, phase) {
    if (!node || typeof node !== 'object') return;
    if (node.kind === 'AssignmentStatement' && pending.has(node.target)) {
      const x = node.expression;
      const site = { variable:node.target, owner, phase };
      if (x?.kind === 'BinaryExpression' && ['+','-'].includes(x.operator) &&
          x.left?.kind === 'NameExpression' && x.left.parts?.length === 1 &&
          x.left.parts[0] === node.target && x.right?.literalType === 'int' &&
          /^\d+$/.test(String(x.right.value))) {
        const k = BigInt(x.right.value) * (x.operator === '+' ? 1n : -1n);
        if (k && k <= limit && k >= -limit) {
          site.delta = String(k);
          site.firstUnsafeOperand = String(k > 0 ? limit-k+1n : -limit-k-1n);
        }
      }
      sites.push(site);
      return;
    }
    for (const child of Object.values(node)) visit(child,owner,phase);
  }
  if (pending.size) {
    for (const t of model.transitions) visit(t.action,t.id,'action');
    for (const s of model.states) for (const phase of ['entry','exit']) visit(s[phase],s.name,phase);
  }
  return sites;
}
module.exports = { integerSites };
