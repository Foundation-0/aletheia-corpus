## Summary

For integers $k \ge 1$ and $s \ge 1$, let $D_k(s)$ denote the least integer $N$ such that every 2-colouring of $[s, N]$ contains pairwise distinct monochromatic integers $x, y, z \in [s, N]$ satisfying $x + ky = z$. Across the entire positive-integer quadrant $(k, s) \in \mathbb{Z}_{\ge 1}^2$, the exact threshold is

$$D_k(s) = \begin{cases} 9 & \text{if } (k, s) = (1, 1), \\ (k^2 + 3k + 1)s + k + 2 & \text{for all other } k \ge 1, \, s \ge 1. \end{cases}$$

In particular, setting $s = 1$ gives $D_k(1) = (k + 1)(k + 3)$ for every $k \ge 2$ (increasing the repetition-allowed weighted Schur benchmark $k^2 + 3k + 1$ of Khamseh (2020) by exactly $k + 2$), while $(k, s) = (1, 1)$ is the unique sporadic exception to $(k^2 + 3k + 1)s + k + 2$ across all $k \ge 1, s \ge 1$, because at $N = 8$ the partition $\{1, 2, 4, 8\} \sqcup \{3, 5, 6, 7\}$ avoids distinct $x + y = z$.

This pull request adds `studies/shifted-distinct-weighted-schur/`, containing a standalone `Init`-only Lean 4.36.0 proof (`complete_threshold` and `nonunique_s1_ge3`) and an independent exact-integer Python verifier.

## Mechanism

- **Sharp lower bound for all $k \ge 1, s \ge 1$ (`lower_ge1`):** Set $p = (k + 1)s + 1$, $m = (k + 1)p + 1$, and $N = m + ks = (k^2 + 3k + 1)s + k + 2$. Colouring $[p, m - 1]$ blue and $[s, p - 1] \cup [m, N - 1]$ red avoids distinct monochromatic $x + ky = z$ on $[s, N - 1]$: distinct pairs from $[s, p - 1]$ land strictly inside $[p, m - 1]$, distinct pairs from $[p, m - 1]$ land at or above $m$, and any pair using an element at least $m$ reaches at least $m + s \ge N$ (with equality $m + ks = N$ when $k = 1$, and strictly above $N$ via $k \ge 2$ when the large element multiplies $k$).
- **Parametric upper bound for $k \ge 2, s \ge 1$ (`small`, `upper`, `sharp`):** Assuming an avoiding colouring on $[s, N]$, the lemma `small` first forces $[s, 2s]$ monochromatic by routing $d \in \{s+1, s+2, 4\}$ through $s + b$. Writing $p = (k+1)s + 1$ and $q = p + 1 - k$, this pins $f(p) \neq f(s)$, then forces $f(q) = f(s)$ via the chain through $p + ks$ and $p + kq$, and closes at the endpoint $(s + 2 + ks + kp) + ks = N$.
- **Complete $k = 1$ closure (`sharp_k1_s1`, `sharp_k1_ge2`, `complete_threshold`):** For $k = 1$, `small` no longer fits inside $5s + 3$, yet the formula $D_1(s) = 5s + 3$ still holds for every $s \ge 2$. For $s \ge 4$, the 12-vertex symbolic hypergraph $\{s, s+1, s+2, s+3, 2s, 2s+1, 2s+2, 2s+3, 3s, 3s+3, 4s+3, 5s+3\}$ carries 16 symbolic sum edges and admits zero valid 2-colourings (`upper_k1_ge4`), while $s = 2$ ($N = 13$, 9-vertex core) and $s = 3$ ($N = 18$, 10-vertex core) close directly (`upper_k1_s2`, `upper_k1_s3`). At $s = 1$, `[1, 9]` is forced (`upper_k1_s1`) and `{1, 2, 4, 8} ⊔ {3, 5, 6, 7}` certifies $D_1(1) = 9$ (`lower_k1_s1`).
- **Boundary non-uniqueness (`nonunique_s1_ge3`):** For $s = 1$ and every $k \ge 3$, flipping $2k + 2$ from blue to red preserves avoidance on $[1, D_k(1) - 1]$ because $2k + 2 = 2 + k \cdot 2$ is protected purely by distinctness $x \neq y$ and $1 + k(2k + 2) > k^2 + 4k + 2$ holds iff $k \ge 3$. At $k = 2, s = 1$, flipping $2k + 2 = 6$ fails immediately via $1 + 2 \cdot 6 = 13$.

Scope note: all results above are derived independently; worldwide publication priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`ShiftedDistinctWeightedSchur.lean`):** `import Init` only, compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 17 public theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact-integer Python verifier (`verify_shifted_distinct_weighted_schur.py`):** AST-audited zero bare `assert` statements, zero floats, and zero floating-point divisions; byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking 70 cases in $k \in [2, 15], s \in [1, 5]$ (140 negative controls), 20 cases at $k = 1, s \in [1, 20]$ (41 negative controls), 13 non-uniqueness witnesses at $s = 1, k \in [3, 15]$ with the explicit $k = 2$ negative control, and 12 exhaustive DPLL uniqueness counts across $k \in [1, 4], s \in [1, 3]$.
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/shifted-distinct-weighted-schur/README.md`
- `studies/shifted-distinct-weighted-schur/ShiftedDistinctWeightedSchur.lean`
- `studies/shifted-distinct-weighted-schur/verify_shifted_distinct_weighted_schur.py`
- `studies/shifted-distinct-weighted-schur/lakefile.toml`
- `studies/shifted-distinct-weighted-schur/lean-toolchain`
- `studies/shifted-distinct-weighted-schur/HEADLINER_ENTRY.json`
- `studies/shifted-distinct-weighted-schur/SHA256SUMS`
