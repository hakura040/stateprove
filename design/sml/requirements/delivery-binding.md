## BIND-1 Pin a child after the designated delivery

Before the designated one-shot input, wait even if a matching child exists.
Immediately after that input, resolve the local child path from the root.
Pin the concrete address and incarnation once. If the path cannot be resolved,
stop with an inconclusive result. Never retarget a later incarnation.

The same OBSERVE input may be triggered by a new incarnation at a stable
snapshot or a specified time-grid point after timer processing. Detect
appearance relative to the prior snapshot. Without a path, require a unique
new descendant. Never guess between simultaneous candidates. Preserve the
binding when comparing delivery orders and replaying the witness.
