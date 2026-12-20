For six rows, the same explicit colouring minimises every nondecreasing discrete convex cost of the pair-and-colour codegrees. In particular it gives the exact bipartite Ramsey multiplicity for every size of the other side and every $t\geq2$.

Write $n=5q+r$ with $0\leq r<5$. For every $n\geq0$ and $t\geq2$, the minimum number of monochromatic copies of $K_{2,t}$ over red–blue edge-colourings of $K_{6,n}$, with the two-vertex part on the six-vertex side, is

$$
30\binom qt+6r\binom q{t-1}+
\begin{cases}
4\binom{q-1}{t-2}& n\equiv5\pmod{10},\\
0&\text{otherwise}.
\end{cases}
$$

Each column contributes at least six to the sum of codegrees. Ordinarily the resulting convex lower bound is attained by balancing those codegrees. The parity partition of the rows forces an additional excess of four when $n$ is five modulo ten, since a hypothetical smaller excess would require an odd sum of crossing red codegrees from balanced columns. A ten-column block and explicit remainders attain both bounds, including the exceptional distribution $4,22,4$ on $q-1,q,q+1$.

## Verification

The standalone formalisation in `SixRowBipartiteRamsey.lean` uses `Init` alone in Lean 4.36.0. `sharp` proves simultaneous convex minimisation, including an explicit attaining colouring, and `ramsey` specialises the result to binomial costs. All 15 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

`verify.py` independently checks 2,323 parameter pairs by exact integer dual bounds and construction scores. A direct search over column multisets checks the four rectangle minima for $5\leq n\leq8$, and negative controls check the exceptional correction and a damaged block. All three isolated execution modes produce byte-identical output.
