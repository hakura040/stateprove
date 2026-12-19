## BIND-1 Pin a child after the designated delivery

Before the designated one-shot input, wait even if a matching child exists.
Immediately after that input, resolve the local child path from the root.
Pin the concrete address and incarnation once. If the path cannot be resolved,
stop with an inconclusive result. Never retarget a later incarnation.
