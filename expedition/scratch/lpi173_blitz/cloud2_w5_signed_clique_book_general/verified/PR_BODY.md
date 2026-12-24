## Summary

Let $G_{m,n} = K_4 \vee (m K_1 \sqcup n K_2)$ be the mixed hyperbook formed by gluing $m$ copies of $K_5$ and $n$ copies of $K_6$ along a common $K_4$ spine. For any edge signing $\sigma$, let $\ell(G_{m,n}, \sigma)$ denote the minimum number of negative edges over all switching-equivalent signings, and $F(G_{m,n}) = \max_\sigma \ell(G_{m,n}, \sigma)$ the maximum frustration index.

Across the entire non-negative integer quadrant $(m, n) \in \mathbb{N}^2$, the exact maximum frustration index is

$$F(G_{m,n}) = \left\lfloor \frac{24 + 10m + 25n}{8} \right\rfloor - \mathbf{1}_{(m, n) \in \mathcal{E}},$$

where the exception set $\mathcal{E} \subset \mathbb{N}^2$ consists precisely of three infinite congruence families and five sporadic boundary points:

$$\mathcal{E} = \{(4t, 0) : t \ge 0\} \;\cup\; \{(0, 8t) : t \ge 1\} \;\cup\; \{(1, 8t + 7) : t \ge 0\} \;\cup\; \{(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)\}.$$

In particular, for every $m \ge 5$ and $n \ge 1$ the floor formula holds with zero exceptions: $F(G_{m,n}) = \lfloor(24 + 10m + 25n)/8\rfloor$. Every signing satisfies the strengthened defect bound

$$8\,\ell(G_{m,n}, \sigma) + 3\,b(\sigma) \le 24 + 10m + 25n,$$

where $b(\sigma)$ counts paired $K_2$-pages that fail to form an all-negative-triangle pair with the spine; whenever $(24 + 10m + 25n) \bmod 8 < 3$ (in particular when $2m + n \equiv 0 \pmod 8$), any signing attaining the floor must have $b(\sigma) = 0$.

This pull request adds `studies/k4-spine-hyperbook-frustration/`, containing a standalone `Init`-only, **zero-axiom** Lean 4.36.0 proof (`complete_exact_frustration` and all 33 supporting theorems) alongside an independent exact-integer Python verifier.

## Mechanism

- **Averaging over eight normalised spine states (`upper`, `rigidity_mod8`):** Fixing vertex $3$ of the $K_4$ spine to $+1$ leaves eight spine switch states $X = \mathbb{F}_2^3$. Optimising each private page independently gives mass $24$ for the spine (`spine`), $10$ for every single $K_1$-page (`single`), and mass at most $25$ for every paired $K_2$-page—strictly $25$ on twin-negative pages (`fine = 0`) and at most $22$ otherwise (`paired`, defect penalty $3$). Summing over $X$ yields $8\ell + 3b(\sigma) \le 24 + 10m + 25n$.
- **Attainment on $m \ge 5, n \ge 1$ (`seeds`, `step`, `sharp`):** 64 explicit residue certificates covering $(m, n) \in [5, 12] \times [1, 8]$ combine with two uniform period-8 page extensions (`rows`: adding all 8 single-page types adds $+10$ to every spine state, and adding all 8 twin paired-page types adds $+25$ to every spine state).
- **Mod-2 parity lock on $n = 0$ (`upper_n0_even`, `upper_n0_mod4`, `exact_n0_attains`):** Both `core s x` and `one u x` obey $f(x) \equiv f(0) + \mathrm{pop}(x) \pmod 2$. When $n = 0$ and $m$ is even, the total cost splits into opposite parities on the four even-weight and four odd-weight states of $\mathbb{F}_2^3$, forcing $8k + 4 \le 24 + 10m$. At $m = 4t$ ($t \ge 0$, starting at $F(K_4) = 2 < 3$), this cuts the floor by $1$; at $m = 4t + 2$, $24 + 10m \equiv 4 \pmod 8$ already absorbs the slack of $4$.
- **Distance-2 neighbourhood inversion identity (`n2_twin`, `n2_obstruction`, `upper_m0_mod8`, `upper_m1_mod8_7`, `upper_sporadic_*`):** For every $u, v \in \mathbb{F}_2^3$, summing the twin paired-page cost $B_{25}[v]$ over the three states $N_2(u) = \{x : \mathrm{dist}(u, x) = 2\}$ obeys the exact inversion identity
  $$\sum_{x \in N_2(u)} B_{25}[v][x] = 9 + 3\delta_{u, v}.$$
  Consequently, whenever $b(\sigma) = 0$ (forced whenever $(24 + 10m + 25n) \bmod 8 < 3$), the paired-page variables disappear modulo $3$ and as a lower bound:
  $$\sum_{x \in N_2(u)} (\mathrm{core}(s, x) + A(a, x)) + 9n \le \sum_{x \in N_2(u)} \mathrm{cost}(x), \qquad \sum_{x \in N_2(u)} (\mathrm{core}(s, x) + A(a, x)) \equiv \sum_{x \in N_2(u)} \mathrm{cost}(x) \pmod 3.$$
  This single identity immediately rules out $(0, 8t)$ for all $t \ge 1$ (no spine signing has all $N_2$-sums divisible by $3$), rules out $(1, 8t + 7)$ for all $t \ge 0$ (no $(s, v, x_0)$ matches a single $+1$ bump modulo $3$ across all $u \in X$), and—after normalising $s \in \mathrm{Fin}\ 64$ to $\mathrm{Fin}\ 8$ by spine switching and sorting $a$—rules out all five sporadic points $(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)$.
- **Complete boundary attainment (`boundarySeeds`, `complete_exact_frustration`):** 53 explicit boundary certificates covering $n = 0$ ($m \in [0, 7]$), $m \in [0, 4], n \in [1, 8]$, and the five post-sporadic lifts $(0, 10), (1, 14), (2, 13), (3, 10), (4, 16)$ extend by period-8 steps across the rest of $\mathbb{N}^2$.

### Exact Boundary Table ($m \in [0, 5], n \in [0, 10]$; `*` marks $F = \lfloor(24+10m+25n)/8\rfloor - 1$)

| $m \backslash n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 2* | 6 | 8* | 12 | 15 | 18 | 21 | 24 | 27* | 31 | 34 |
| **1** | 4 | 7 | 10 | 13 | 16 | 19 | 22* | 25* | 29 | 32 | 35 |
| **2** | 5 | 8 | 11 | 14 | 18 | 20* | 24 | 27 | 30 | 33 | 36 |
| **3** | 6 | 9 | 12* | 16 | 19 | 22 | 25 | 28 | 31 | 34 | 38 |
| **4** | 7* | 11 | 14 | 17 | 20 | 23 | 26 | 29 | 32* | 36 | 39 |
| **5** | 9 | 12 | 15 | 18 | 21 | 24 | 28 | 31 | 34 | 37 | 40 |

Scope note: all results here are derived independently; worldwide publication priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`K4SpineHyperbookFrustration.lean`):** `import Init` only, compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 34 public theorems have **zero axiom dependencies** (`does not depend on any axioms`—not even `propext`, `Classical.choice`, or `Quot.sound`), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact-integer Python verifier (`verify_k4_spine_hyperbook_frustration.py`):** AST-audited zero bare `assert` statements, zero floats, and zero floating-point divisions; byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking all 16 unnormalised spine states, 1,024 main periodic witnesses, 197 boundary witnesses, 128 rigidity negative controls, 4,160 infinite mod-3 obstruction checks, and 50,048 sporadic non-attainability checks across all 64 spine signings.
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/k4-spine-hyperbook-frustration/README.md`
- `studies/k4-spine-hyperbook-frustration/K4SpineHyperbookFrustration.lean`
- `studies/k4-spine-hyperbook-frustration/verify_k4_spine_hyperbook_frustration.py`
- `studies/k4-spine-hyperbook-frustration/lakefile.toml`
- `studies/k4-spine-hyperbook-frustration/lean-toolchain`
- `studies/k4-spine-hyperbook-frustration/HEADLINER_ENTRY.json`
- `studies/k4-spine-hyperbook-frustration/SHA256SUMS`
