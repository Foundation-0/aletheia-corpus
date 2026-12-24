# Kelly–Ulam: exact smaller-deck overlap by a determinant

**2026-12-17, #1643. Research only.** This evaluates the complete ordinary smaller-deck overlap of the [unblown middle-layer selector pair](UNBLOWN-SELECTOR-CORE-CARDS.md) for 1≤r≤t/2 deletions, including every mixture of core and leaf deletions. It does not resolve the general conjecture or optimize overlap across all graph pairs.

Let a₁<…<a_t be the original positive port loads in the first graph, with the second graph obtained by an odd permutation of these loads. Let q be the common marker load, N=2 binom(t,t/2) the number of state vertices, and n=N+t+1+q+∑a_i. Decks are multisets of ordinary unlabeled graphs; write D_r for binom(n,r) minus their common-card multiplicity.

## Finite formula

Sum over these choices:

- j=0 or 1 missing ports and ε=0 or 1 missing marker;
- u≥0 missing states, with k=j+ε+u≤r;
- an increasing list of t−j distinct nonnegative residual port loads y;
- if the marker survives, one residual marker load m in [0,q]; if absent, use a single choice with no m.

Use matrix columns indexed by the entries of y, and if j=1 append one star column. Its row for original load a is

    B_(a,y)(z) = binom(a,y) z^(a−y)   if y≤a, and 0 otherwise;
    B_(a,star)(z) = (1+z)^a.

For the marker use W(z)=binom(q,m)z^(q−m) if it survives and W(z)=(1+z)^q otherwise. Then

    D_r = ∑ binom(N,u) · | [z^(r−k)] W(z) det B(z) | .

All sums are finite: residual port loads can be restricted to [0,max a_i]. The coefficient is taken *before* absolute value. The omitted-load column sums over deleted leaves of an omitted port, not over attached survivors. Surviving leaves of an omitted host become isolated vertices.

## Why the unlabeled cards yield this formula

For 1≤r≤t/2 the 2-core of any card is exactly its surviving bare core. The degree tests from the [previous checkpoint](UNBLOWN-SELECTOR-CORE-CARDS.md#intrinsic-recognition-after-deletions) still identify the ports and the marker after stripping the decorations; they do not depend on how many leaves were removed. Thus the card determines k,j,ε,u, the multiset y of residual port loads (zero loads allowed), and m when present. These data partition the ordinary types into disjoint buckets. The number of isolates is already determined in a bucket: it is n−r minus the surviving core order and all attached-leaf counts. Therefore, at fixed bucket and port assignment, the isomorphism type depends only on the set of deleted states, not which leaves were chosen or which absent host an isolate came from.

Index the original positions by load order in the first graph. A port assignment specifies the placement of all entries in y plus j identical stars in these coordinates. Fix an assignment. For each deleted state set of size u, the multiplicity is the same, given by the coefficient of z^(r−k) in W times the product of the corresponding row/column factors. This follows by choosing retained leaves at present hosts and choosing deleted leaves freely at absent hosts. When all u-subsets of states are counted once, their pushforward is a multiset of binom(N,u) ordinary types. Any two assignments related by an even permutation have identical such multisets, via the canonical even action on state subsets.

If the multiset of assigned symbols has a repeated entry, its stabilizer contains an odd transposition. All assignments then form one alternating orbit. Swapping original loads between the graphs permutes assignments with their coefficient weights unchanged, so their weighted totals and hence their entire ordinary-type multiplicities agree. This handles all j≥2 as well as repeated residual loads. No claim is required about parity recognition with several ports absent.

Otherwise there are exactly two alternating orbits. Their ordinary type supports are disjoint. Indeed an isomorphism must align the distinct visible residual loads. When there is one missing port its correspondence is also forced; each nonempty state fiber has its full support recoverable from visible incidences and its known size t/2. The exchange-connectivity and complement-edge argument of the [pure core analysis](UNBLOWN-SELECTOR-CORE-CARDS.md#the-case-of-at-most-one-missing-port) applies without change, because decorations do not affect that stripped-core argument. It forces the full alignment even, contradicting membership in opposite orbits. This logic permits empty support fibers as long as r≤t/2 and works for singleton fibers by testing nonedges as well as edges.

Write E and O for the sums of coefficient weights over the even and odd assignments in the first graph, using the displayed column order to fix the sign convention. In the second graph the load placement is odd, so E and O are interchanged in the two orbit multisets. Within each orbit the fixed multiset of binom(N,u) types may itself contain repetitions, but it is multiplied uniformly by E or O. The unmatched count of each parent in this bucket is therefore binom(N,u)|E−O|. The alternating expansion of the determinant gives precisely the stated expression for E−O. Summing over the disjoint buckets proves the formula.

## Boundary checks

- With r=1 and consecutive positive loads, the formula agrees with b+m₀+q for smallest original load m₀ and bare order b. Single core cards cannot match; a port-leaf card matches exactly when it creates a duplicated load. Marker-leaf cards do not match.
- Restrict to the r-core-deletion subdeck by k=r. At zero leaf deletions, j≥2 has identical multiplicities, and every other bucket has only one admissible load assignment per parent, in opposite alternating orbits. The common multiplicity is the [pure core formula](UNBLOWN-SELECTOR-CORE-CARDS.md).
- With j=0 the degree of the port-leaf monomial in any nonzero determinant term is ∑a_i−∑y. The determinant reduces to a signed count of assignments of distinct residuals, not simply the number of patterns with a repeated load. With j=1, different missing original loads can contribute to the same bucket with opposite signs; summing absolute values before the coefficient extraction would generally overcount.

## Sources and scope

[Ivanov §3](https://arxiv.org/html/2608.11930v1) is the prior single-deletion parity overlap construction, for a separate strong conjecture. [Groenland, Johnston, Scott and Tan](https://arxiv.org/abs/2103.13359) study reconstruction from smaller decks, including reconstruction of trees and deck-visible invariants. [Dufresne et al.](https://arxiv.org/abs/2604.16567) study reconstruction via invariant theory. Targeted searches did not establish a prior identical formula or an accepted general resolution. Priority remains unclaimed. Direct written audit checked that absent host leaves contribute isolates only, assignment parity is used only for distinct symbols, and both parity sums are computed within the same intrinsic bucket. No independent review, formal verification or main catalogue claim.
