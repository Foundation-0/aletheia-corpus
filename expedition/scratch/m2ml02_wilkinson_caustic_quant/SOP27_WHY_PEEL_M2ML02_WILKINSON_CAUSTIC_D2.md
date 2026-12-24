# Terminal pass on the common INT4 fixed state

BEDROCK_MARKER: YES

**L0.** The 56 mergers after strict unit ejection all start and end at the same anchor. Rotating the repeated pair first gives zero mergers.

**L1.** At a common candidate $z$, both signed update values must belong to the same scalar cell in every coordinate. The difference of the two preimages is $Bv/2$. A pair may remain indistinguishable even when $B$ is invertible.

**L2.** Saturation is a potential exception to a width argument. For $w=z-c$, inward faces still give $w^\top Bw\le2\|w\|_1$. Since $B-I\succ0$, the Euclidean displacement is below $2\sqrt2$. Both anchors are at least five steps from saturation. Thus every candidate is interior.

**L3.** At the odd anchor, a limiting equality requires a tied even coordinate, with odd displacement and zero component of $Bw$. The other coordinate alone cannot pay for that displacement since $2|t|\le1+t^2$. Consequently a shared state exists precisely for strict $\|Bv\|_\infty<2$, and the anchor suffices.

**L4.** The integer lower bound on $\|B(1,-1)^\top\|_\infty$ is two. Only radius $3/4$ and maximum exactly two can pass. After the order-four transform the second component of the kick before division by four is at least three. [The proof and exhaustive comparison](SHARED_CELLS.md) include both endpoint signs and every admissible matrix.

**L5.** Bedrock is integer parity, a two-coordinate sum of squares and strict positivity. Enumeration gives 16 accepting matrix and target pairs among 1,808. This is a post-observation classification, with no selection on the held-out seeds and no extension to higher dimension.

The five neighbours are target composition (U-1), nonuniform cell faces (U-2), the gate crossover at a half-step (U-3), conditioning plus state separation (U-4) and explicit next-state enumeration (U-5). The first and fourth are decided here in this family. The second, third under changing gate and fifth with memory remain tests in [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md).

SECOND_ORDER_EMERGENCE: NONE
