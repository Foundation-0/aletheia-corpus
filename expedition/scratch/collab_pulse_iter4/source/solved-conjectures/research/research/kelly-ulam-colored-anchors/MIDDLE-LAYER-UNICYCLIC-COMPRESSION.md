# Kelly–Ulam: size barrier and compression for unicyclic witnesses

**2026-12-16. Restricted research result, issue #1643.** For either middle-layer pair, every distinguishing unicyclic homomorphism source of attachment depth at most two has order at least binom(t,2)+2t−2, even with a cycle of arbitrary length. Separately, with attachments of arbitrary depth, any distinguishing unicyclic source can be replaced without increasing order or depth: in the even family the new cycle has no shallow positions, and in the odd family there is at most one shallow position between consecutive deeply decorated positions. Here a shallow position means the attached tree is empty or consists only of leaves. In the odd compressed witness any remaining shallow positions are bare. Neither result establishes the smallest order of an unrestricted witness.

## 1. The size barrier for any cycle length at depth two

Let s be the source cycle length, M the number of vertices at depth one off the cycle, and L the number at depth two. Let r be the number of cycle positions with an attachment reaching depth two. As in the [signed trace decomposition](MIDDLE-LAYER-UNICYCLIC-BRANCH-BARRIER.md#1-reduce-the-weighted-cycle-to-the-signed-support-sector), all contributions except the uniform-clone antisymmetric sector agree across the hosts. That sector uses the matrix B±=3I+4(E±C), with E the signed exchange and C the signed closure adjacency. The tree weights are matched diagonal matrices on supports.

Expand the trace by its ordered s support slots. Only terms with an odd number of C steps contribute to the difference. Each such signed coefficient is the product of the E and C signs times a common positive scalar depending on the numbers of held and moved steps. An odd relabeling of ports preserves those numbers and reverses the signed coefficient. No simplicity or minimal length of the itinerary is needed: if it revisits a support or holds at a support, the canonical wedge action still preserves E signs and reverses every C sign, with orientation-basis changes cancelling around the closed walk.

A vertex at depth one with a children contributes the same [factor as before](MIDDLE-LAYER-HOM-ORDER-GAP.md#1-depth-two-tree-weights-on-a-negative-support-cycle) at the state of support S, namely

    K_a + Σ_(j in S) (d+x_j)^a.

The constants depend on the fixed marker padding and bare core, not on the port loads x_j. If a=0 this factor is entirely constant, since a support has size h; absorb it as such without requesting a port. The differential trace is therefore an alternating load polynomial of degree at most L, which vanishes for L<k=binom(t,2).

For the depth-one bound, fix a term choosing a port or a constant in each factor. Its port requests range only over the r deep cycle positions. If two ports have identical request sets, transposing them pairs the signed itinerary coefficients with their negatives without changing any request or hold pattern. Thus a possibly nonzero term needs t distinct request sets. There are at most one empty and at most r singleton sets, so their total size is at least

    (t−1) + max(0,t−1−r).

Each request uses at least one depth-one vertex, so this is a lower bound on M. Since s≥r, we obtain s+M≥2t−2 and thus s+M+L≥k+2t−2. More explicitly, the bound is at least k+2t−2+(s−r) if r≤t−1, and at least k+s+t−1 otherwise. This extends the [shortest-cycle-only size barrier](MIDDLE-LAYER-HOM-ORDER-GAP.md).

## 2. Compression at arbitrary attachment depth

Retain just the r cycle positions with attachments of depth at least two. By the [deep-branch lower bound](MIDDLE-LAYER-UNICYCLIC-BRANCH-BARRIER.md), a distinguishing source has r≥g=h+1. In the differential trace, the shallow weights are scalar (the same in the two hosts) and can be pulled out. For two successive retained positions separated by ℓ source edges, the bridge is then B±^ℓ.

In the even family (E±C)²=(h²+1)I, so every bridge is a linear combination of I and B± with coefficients independent of the host. In the odd family, E acts as h+1 on wedges containing u and as −h on wedges in its orthogonal complement; C is zero on the first subspace and squares to t on the second, with no component mixing. Consequently E±C is annihilated by

    (X−(h+1)) ((X+h)^2−t).

Equivalently B± is annihilated by a common monic cubic after the affine change of variables. Every bridge is a linear combination of I, B±, and B±² with host-independent coefficients. A bridge of length one can be kept unchanged, so no replacement length need exceed the original ℓ.

Expand this product around the cycle. Each summand replaces each bridge by one of those powers. Power zero identifies the neighboring cycle positions, multiplying their rooted-tree weights. This is represented by gluing their disjoint trees at the common root. Power one contributes one edge; power two inserts one bare intermediate position. If the new total cycle length is less than g, the term has zero difference by the negative-walk bound: expanding each retained adjacency step into I,E,±C can use no more nontrivial steps than the new length. This also eliminates the length-zero, length-one and length-two formal words that would not represent a simple cycle. Any nonzero summand therefore gives a valid unicyclic source with cycle length at least g. Its differential trace is exactly the original homomorphism-count difference for that new source, because its symmetric and antisymmetric zero-sum clone sectors cancel independently.

Some summand must distinguish. Its cycle is no longer than the original, attachments at retained positions are glued without increasing maximum depth, and every old shallow attachment is discarded. In the even case every position of the new cycle has a deep attachment. In the odd case there is at most one bare position between such positions: it can only come from a power-two bridge. In particular an order-minimal separating source in the even family cannot have any shallow position. In the odd family a minimal source cannot have a run of two shallow positions, or any leaves at a shallow position, since the compression would strictly lower its order in either case.

## Attribution and checks

[Bilu–Linial](https://arxiv.org/abs/math/0312022) give the standard sign-sector method for two-lifts. [Ivanov](https://arxiv.org/abs/2608.11930v1) precedes this work on the parity/card-overlap mechanism. The new scope is all unicyclic lengths for the order bound at depth two, and order-nonincreasing cycle compression at arbitrary depth in these particular selectors. Direct written audit checked repeated support visits, the common cubic, and removal of short formal cycles. No independent review, formal verification, priority claim, or resolution of ordinary Kelly–Ulam.
