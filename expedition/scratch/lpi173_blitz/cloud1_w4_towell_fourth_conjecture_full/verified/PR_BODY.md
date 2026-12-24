## Summary

Adds a Pure-`Init` Lean 4.36.0 formalisation and independent exact-integer Python oracle under `studies/towell-distinct-rado-4t-plus-1/` establishing the exact distinct-variable Rado thresholds for the infinite residue class $k = 4t + 1$ ($t \ge 2$):

$$R_2^{\neq}(4t + 1) = 4t^2 + 6t + 3 = \frac{k^2 + 4k + 7}{4}.$$

Together with the companion $k = 4t - 1$ ($t \ge 3$) study (`studies/towell-distinct-rado-4t-minus-1`), this completes the exact formula $R_2^{\neq}(k) = (k^2 + 4k + 7)/4$ for **every odd integer $k \ge 9$** of Towell's fourth distinct-variable Rado conjecture (March 2026, [DOI 10.5281/zenodo.19154853](https://doi.org/10.5281/zenodo.19154853)), leaving only the finite odd exceptions $R_2^{\neq}(3) = 11$, $R_2^{\neq}(5) = 14$, $R_2^{\neq}(7) = 22$ and the even-$k$ classes.

For any odd $k = 2m - 1$ ($m = 2t + 1$), painting $[1, m] \cup \{k, 2k\}$ red and its complement in $[1, m^2 + m]$ blue isolates red solutions because every red sum is at most $3k$ and the interval $(k, 2k)$ is empty, while every blue pair $(z, w)$ satisfies $z + kw \ge (m + 2) + k(m + 1) = 2(m^2 + m) + 1$, exceeding the maximum blue sum $2(m^2 + m) - 1$. The moment $N$ reaches $m^2 + m + 1 = 4t^2 + 6t + 3$, the top blue-ceiling equation $(N - 1) + N = (2t + 3) + (4t + 1)(2t + 2)$ enters $[1, N]$ and closes a minimally two-colour-UNSAT $66$-equation $4$-uniform hypergraph over $23$ parametric integer coordinates. All $66$ hyperedges stay inside $[1, N]$ with four pairwise distinct elements for every $t \ge 2$ (projecting onto $17$ distinct integers at $t = 2$, $22$ at $t = 3$, and $23$ for all $t \ge 4$, with no intra-edge collisions), so a single finite Boolean refutation resolves every $t \ge 2$ simultaneously.

### Main formalised results (`TowellDistinctRado4tPlus1.lean`, namespace `TowellOne`)

- `force`: Proves the $23$-variable, $66$-clause $4$-uniform hypergraph is two-colour-UNSAT via colour symmetry and an explicit $49$-leaf DPLL refutation.
- `upperShift`: Instantiates `force` at the $23$ parametric integer coordinates ($S = t - 2 \ge 0$), verifying range bounds, pairwise edge distinctness, and exact polynomial identities $x + y = z + (4S + 9)w$ for all $66$ equations.
- `redImpossible`, `blueImpossible`, `lowerGeneral`: Proves `paint (2*S + 5) (4*S + 9)` avoids every distinct monochromatic solution on $[1, 4S^2 + 22S + 30]$.
- `exactShift`, `exactOne`: Combines upper and lower bounds to prove `Exact (4 * t + 1) (4 * (t * t) + 6 * t + 3)` for every `t ≥ 2`.
- `thresholdControl`: Proves `¬ Hit 5 13 paintFive` ($\text{red} = \{1, 2, 3, 5, 9, 10\}$), establishing sharpness of the threshold $t \ge 2$.

### Verification

- **Lean 4.36.0 (`import Init` only):** Compiled with `lean -DwarningAsError=true` (`6.97s`) and replayed independently with both `leanchecker -v` (`4.13s`) and `leanchecker --fresh` (`57.98s`). Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; all ten public theorems (`monoCases`, `force`, `liftEdge`, `upperShift`, `redImpossible`, `blueImpossible`, `lowerGeneral`, `exactShift`, `exactOne`, `thresholdControl`) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
- **Exact-integer Python oracle (`verify_towell_rado_4tplus1.py`):** Zero AST `Assert` nodes and zero floats/true-divisions; passes with byte-identical stdout (`PASS`) under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking hypergraph UNSAT, all $66$ individual edge-deletion negative controls, universal Newton-difference positivity/identity checks for all $t \ge 2$, explicit evaluation at $t \in [2, 1001] \cup \{10^{100}\}$, direct red-set enumeration for $t < 32$, and full-interval SAT thresholds for $k \in \{3, 5, 7, 9, 11, 13\}$.

### Scope note

Even values of $k$ remain outside this formalisation. Worldwide literature priority has not been independently certified.
