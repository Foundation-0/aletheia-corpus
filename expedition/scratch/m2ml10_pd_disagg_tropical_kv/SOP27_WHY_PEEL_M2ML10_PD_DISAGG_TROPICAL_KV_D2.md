# SOP-27 second peel · When is waiting free?

BEDROCK_MARKER: YES

L0. The first finish time can be unchanged while a prefill stalls. Hold order and rates fixed.

L1. The predecessor that bound a later operation can remain the last one to finish after another predecessor is delayed.

L2. Looking at a single delay is insufficient. A path can chain several reservation dependencies and add their intervening service times.

L3. Label a zero-time edge from departure $j$ to reservation $i$ by $b_{ji}=\sum_{k=j}^i w_k$. It survives iff $K<b_{ji}$. Ordinary edges always survive.

L4. A path is described by a pair of total time and minimum label. If another pair at the same vertex is at least as large in both coordinates, every suffix preserves that comparison by monotonicity of addition and minimum. Thus one can discard the dominated pair for all capacities.

L5. The projection at capacity $K$ takes the maximum time among pairs with label greater than $K$. Projection after extension agrees with deleting unavailable edges before longest-path evaluation. The minimum capacity retaining deadline $m$ is the maximum of the largest job and the labels of paths longer than $m$. This is an order relation in two coordinates. The finite checker enumerates all pairs without depending on pruning.

For fixed times there are at most $1+n(n-1)/2$ possible labels per vertex, including infinity. This compression does not automatically work across varying splits. A shorter path at one split can become longer at another. Preserve the coefficient triples until the rates are fixed.

SECOND_ORDER_EMERGENCE: NONE
