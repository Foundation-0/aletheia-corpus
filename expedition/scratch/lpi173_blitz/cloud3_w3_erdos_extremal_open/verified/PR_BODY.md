## Summary

Adds a Pure-`Init` Lean 4.36.0 formalisation and independent exact Python oracle under `studies/towell-distinct-rado-4t-minus-1/` settling an infinite residue class of Towell's fourth distinct-variable Rado conjecture (March 2026, [DOI 10.5281/zenodo.19154853](https://doi.org/10.5281/zenodo.19154853)):

$$R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1 = \frac{k^2 + 4k + 7}{4} \qquad (k = 4t - 1,\; t \ge 3),$$

where $R_2^{\neq}(k)$ is the least integer $N$ such that every two-colouring of $[1, N]$ contains pairwise distinct monochromatic integers $x, y, z, w$ satisfying $x + y = z + kw$.

Both sides of the equality are completely sharp. On $[1, 4t^2 + 2t]$, colouring $[1, 2t] \cup \{4t - 1, 8t - 2\}$ red and the complement blue avoids every monochromatic distinct solution because blue pairs fall short of the distinct-variable minimum $(2t + 2) + (4t - 1)(2t + 1) = 8t^2 + 4t + 1$ while the isolated red multiples $\{k, 2k\}$ leave $(k, 2k)$ empty and turn every candidate $w \in \{1, 2\}$ solution into a forbidden variable collision. At $N = 4t^2 + 2t + 1$, the top equation $(N - 1) + N = (2t + 2) + (4t - 1)(2t + 1)$ joins $65$ further parametric equations on $21$ affine integers in $[1, N]$ whose $4$-uniform hypergraph admits no two-colouring for any $t \ge 3$. The bound $t \ge 3$ is also sharp: at $t = 2$ ($k = 7$), the red set $\{1, 2, 3, 4, 7, 21\}$ avoids $[1, 21]$ (where the exact threshold is $22$).

### Main formalised theorems (`TowellDistinctRado4tMinus1.lean`)

- `lower`: for all $t \ge 3$, `paint t` (red $= [1, 2t] \cup \{4t - 1, 8t - 2\}$) avoids all pairwise distinct monochromatic solutions of $x + y = z + (4t - 1)w$ in $[1, 4t^2 + 2t]$.
- `upper`: for all $t \ge 3$ and every colouring $C : \mathbb{N} \to \mathrm{Bool}$, $[1, 4t^2 + 2t + 1]$ contains a pairwise distinct monochromatic solution, proved via $66$ parametrically valid equations on $21$ affine integers.
- `sharp`: combines `upper` and `lower`, establishing the exact threshold $R_2^{\neq}(4t - 1) = 4t^2 + 2t + 1$ for every $t \ge 3$.

### Verification

- **Lean 4.36.0 (`import Init` only):** Compiled with `lean -DwarningAsError=true` and replayed independently with both `leanchecker -v` and `leanchecker --fresh`. Zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; every public theorem (`lower`, `upper`, `sharp`) depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Exact Python oracle (`verify_towell_rado_4t1.py`):** Zero AST `Assert` nodes and zero floats/true-divisions; passes identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, regenerating equations from the arithmetic definition and checking $t = 3\dots 8$ lower bounds, all $12$ one-point extensions at $N$, exhaustive Boolean UNSAT on the affine support, and the $k = 7$ ($t = 2$) avoiding witness on $[1, 21]$.

### Scope note

This settles the residue class $k \equiv 3 \pmod 4$ for all $t \ge 3$ ($k \ge 11$). The complementary odd class $k \equiv 1 \pmod 4$ and even $k$ remain open here, and worldwide literature priority has not been independently certified.
