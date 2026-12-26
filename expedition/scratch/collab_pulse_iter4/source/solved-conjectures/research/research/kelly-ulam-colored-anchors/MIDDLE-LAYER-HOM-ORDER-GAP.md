# Kelly–Ulam: order gap for shortest-cycle depth-two homomorphism sources

**2026-12-16. Restricted research result for issue #1643.** Put h=floor(t/2), g=h+1, and k=binom(t,2) for either middle-layer family. If a unicyclic source of cycle length g and attachment depth at most two distinguishes the two hosts by its ordinary homomorphism count, it has at least k depth-two vertices and at least 2(t−1)−g depth-one vertices (distances measured from the cycle). Consequently its order is at least k+2t−2, strictly higher than the exact first induced-count discrepancy k+t+h. The cycle-length and depth hypotheses here are both attainable, by the [uniform witness](MIDDLE-LAYER-SHARP-UNIFORM-DEPTH.md); the new source-order bound is not claimed sharp.

## 1. Depth-two tree weights on a negative support cycle

Fix a source F of the stated type. At cycle position i, every neighbor off the cycle is a depth-one vertex with a_r≥0 children, all at depth two. Index these depth-one vertices by r and write i(r) for their cycle positions. Let M be their number and L=Σ_r a_r the number of depth-two vertices.

By the [shortest-cycle projection argument](MIDDLE-LAYER-ALL-CYCLE-POSITIONS.md#1-what-can-contribute-on-a-cycle-of-length-g), the difference in homomorphism counts comes only from ordered negative support cycles of length g. All other projected image records admit a sign-flip bijection, with equal rooted-tree weights. For a fixed such cycle of supports (S_i), the signed discrepancy from the cycle alone is 2·4^g times its sign product in the first host. The tree weights are equal in the two hosts when the supports are viewed in the aligned load coordinates.

For each depth-one vertex r, with parent mapped to a fixed state over S, its subtree contributes

    Σ_(w adjacent to the state) deg(w)^a_r
      = K_(a_r) + Σ_(j in S) (d+x_j)^a_r.

Here x_j is the port load, d is the common bare port degree, and K_a is independent of S and of the port loads: it sums the contributions from the adjacent state clones, the five undesignated clones at each of the h ports in the support, and the eight markers. These neighbor counts and degrees are independent of the support; marker padding is fixed. Appended leaves do not neighbor a state vertex. The identity applies even when a_r=0, though then the entire factor is a support-independent constant. Multiplying these factors over r gives the rooted-tree weight for the cycle itinerary.

## 2. At least k depth-two vertices

The discrepancy is a polynomial in the t loads, of total degree at most L by the displayed expansion. It is alternating: an odd port permutation sends the ordered negative support cycles bijectively to themselves, with the sign product of each transformed cycle reversed, while carrying its weights to the weights with permuted loads. The sign-product assertion is the canonical wedge action: all exchange signs are preserved and the single closing matching changes sign. This argument also proves invariance under even permutations. Thus the polynomial vanishes identically when L<k: any alternating polynomial is divisible by every difference x_i−x_j, hence by their product of degree k. This applies with any value of the common marker load, which affects only the constants.

## 3. At least 2(t−1)−g depth-one vertices

Expand the product of the displayed factors. For each depth-one position r, choose either its constant contribution or a port index j. Fix one such assignment of constants and port indices before summing over all negative support cycles. For each port j form its request set R_j: the set of distinct source cycle positions i(r) whose r was assigned that port. A cycle contributes to this assignment exactly when its support at every requested position contains the requesting port. This includes assignments with multiple requests for the same port at the same position, which impose only one incidence requirement.

For this fixed assignment, the scalar polynomial factor does not depend on the support cycle. Its coefficient is a common factor times the sum of sign products over the allowed negative cycles. If two ports have identical request sets, the transposition of those ports preserves the admissibility constraints, including when both request sets are empty. It permutes the allowed cycles and negates all their sign products. Their sum is zero. Therefore only assignments with t pairwise distinct request sets can contribute to any discrepancy. This is cancellation for each assignment separately and does not require its polynomial factor to be invariant under the transposition.

At most one request set is empty, at most g are singletons, and every other nonempty set has at least two elements. Since t−1>g in these families, the total size of the request sets is at least g+2(t−1−g)=2(t−1)−g. Each depth-one position accounts for at most one requested port at one source cycle position. Thus M is at least this total for any nonzero assignment, even allowing unused or duplicate positions. This proves the depth-one bound.

The total order is g+M+L≥k+2t−2. Compared with k+t+h, the gap is at least t−h−2, positive for t≥8 in the two families. This is a lower bound on sources with simultaneously shortest cycle and depth at most two, not a bound for arbitrary sources or for a bigger cycle.

## Attribution and audit

[Ivanov](https://arxiv.org/abs/2608.11930v1) precedes the project’s parity/common-card mechanism. [Dell–Grohe–Rattan](https://arxiv.org/abs/1802.08876) describe the wider homomorphism-test framework. The contributions here are the attachment-count constraints from the alternating load polynomial and the individual request-set cancellations. Direct written audit checked the no-gap state weights, repeated requests, empty request sets and strict comparison with the ordinary induced threshold. No independent review, formal verification, priority claim or resolution of Kelly–Ulam.
