# REVIEW-1 — Report comparison
Accept a complete baseline exactly once. An incomplete baseline still permits
reporting a current violation (exit 1). Only a complete, unchanged success
against a complete baseline passes (0). All other comparisons need review (2).
No second current report may change a terminal decision.

## REVIEW-1 input contract
The adapter supplies the following facts to the generated machine (see
packages/cli/src/project.cjs and scope.cjs). The machine owns the decision.
- Complete proof requires a model, PROVED and overflow NONE. Explicit CI rejection,
  failed certificate verification, a trivial true warning or unresolved candidates block approval.
- Exhaustion requires a nonempty complete file set or valid exploration counts and scope.
  Zero transitions require an explicit initial-only scope. UNKNOWN is incomplete.
- Changes include the property fingerprint, TS machine and invariant fingerprints,
  DPP source, event payload domain, assumptions, trace, scope, counts and file membership.
  Reordering the event set alone is irrelevant. Adding or losing a file matters.
- A changed condition requires review even if logically stronger. Comparison does
  not decide implication. Input validation errors return 2 before dispatch.
- tests/project.test.cjs checks the adapter. scripts/check-packages.cjs exercises
  removal of a condition, replacement of an event value, added/removed files,
  missing default exports, empty exploration and weakening an invariant to true.
