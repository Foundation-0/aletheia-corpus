You are an exact-arithmetic pure mathematician running a clean-room Stage-1 exact-$\mathbb{Z}/\mathbb{Q}$ certification for **`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`** (discrete convex geometry, finite $L^1$ cut-metric CND operators, and ternary coding obstructions).

### Output Directory
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_radon_hull_cut_braid/` containing:
1. `verify_collab_radon_hull_cut_braid.py` (Pure stdlib `fractions.Fraction`, `int`, `math.gcd`, `itertools` — **ZERO floats in certification path**, **ZERO bare `assert`s**, **ZERO unseeded RNG**, **ZERO hardcoded `/home/` paths** — use `Path(__file__).resolve().parent`!).
2. `COLLAB_RADON_HULL_CUT_BRAID_CERT.json` (bit-identical under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with `"all_checks_passed": true`).
3. `FINDINGS.md` (`<=25` lines: exact formulas, verified integer counts, counterexamples, SHA-256, and Pure-`Init` Lean `v4.36.0` formalization blueprint).

### Five Exact-$\mathbb{Z}/\mathbb{Q}$ Pillars to Verify & Certify (100% Clean-Room!)

1. **Pillar 1 — Sharp $k=3$ Eisenstein-Lattice $\mathbb{Z}[\omega]$ Polyiamond Hull-Area Bifurcation (`Y-star(m)` vs `HalfHex(m)`):**
   - On the triangular / Eisenstein lattice $\mathbb{Z}[\omega]$ ($\omega = e^{2\pi i/3}$), compare two explicit families of connected unit-triangle polyiamonds parameterized by $m \ge 1$ (verify both discrete perimeter/boundary step counts AND exact integer triangle-count areas of their $k=3$-direction convex hulls vs polyiamond sizes!):
     - **1-branch `Y-star(m)`:** 3 arms of length $m$ meeting at a central triangle/hexagon core, with exact hull-triangle count $H_Y(m) = 3 m^2 + 6 m + 1$ (verify exact integer coordinates in $\mathbb{Z}^2$ triangular-grid coordinates, verify perimeter / support function values in the 3 Eisenstein directions, and verify the exact closed-form quadratic $3 m^2 + 6 m + 1$ for $m = 1 \dots 20$ AND symbolically!).
     - **Unbranched `HalfHex(m)`:** matching perimeter / boundary-length unbranched configuration with exact hull-triangle count $H_{\text{HH}}(m) = 3 m^2 + 4 m + 2$.
     - **Exact Sharpness Gap:** Prove $H_Y(m) - H_{\text{HH}}(m) = 2 m - 1 > 0$ for EVERY $m \ge 1$ ($= +1$ at $m=1$, $+3$ at $m=2$, $+5$ at $m=3$, $\dots$), proving that branching STRICTLY beats unbranched hulls at $k = 3$ (explaining why $k \ge 5$ is sharp for unbranched optimality, with exact boundary-to-area ratio $\alpha_3 = 1/12$ in normalized perimeter-squared units!).
   - Verify the exact support-function / discrete area formula from explicit vertex coordinates in $\mathbb{Z}[\omega]$ (if the exact geometric coordinates yield a small constant offset vs $3m^2+6m+1$ / $3m^2+4m+2$, report the EXACT integer coordinate construction AND exact hull area honestly with `Law-4` precision!).

2. **Pillar 2 — Exact Algebraic Spectral Gap $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ (Exact Rational / Minimal-Polynomial Identities):**
   - For odd $k \ge 3$ ($k = 3, 5, 7, 9, 11$), compute the exact minimal polynomial $P_k(u) \in \mathbb{Z}[u]$ of $u_k = 4 \eta_k^2 = \tan^2(\frac{\pi}{k})$ using the exact binomial tangent identity $\operatorname{Im}((1 + i t)^k) = 0 \iff \sum_{j=0}^{(k-1)/2} (-1)^j \binom{k}{2j+1} t^{2j} = 0$:
     - $k=3$: $u_3 = 3$ (exact rational $\eta_3^2 = 3/4$!)
     - $k=5$: $u_5^2 - 10 u_5 + 5 = 0$ ($u_5 = 5 - 2\sqrt{5}$, exact bracket in $\mathbb{Q}$)
     - $k=7$: $u_7^3 - 21 u_7^2 + 35 u_7 - 7 = 0$
     - $k=9$: factor out $u - 3$ to get irreducible cubic $u_9^3 - 33 u_9^2 + 27 u_9 - 3 = 0$? (Verify the exact cyclotomic/tangent factor over $\mathbb{Z}[u]$!)
   - Certify exact tight rational brackets $L_k < \eta_k^2 < U_k$ via exact sign changes of $P_k(4 r)$ over $\mathbb{Q}$, AND verify strict monotonicity $\eta_3^2 > \eta_5^2 > \eta_7^2 > \eta_9^2 > \eta_{11}^2 > 0$!

3. **Pillar 3 — Unified Finite $L^1$ Schoenberg / Cut-Metric Conditionally Negative Definite (CND) Operator & $\frac{1}{2} H_4$ Sparse-Cut Certificate:**
   - Every finite cut semimetric $d_S(i, j) = |1_S(i) - 1_S(j)|$ satisfies exact CND identity: for every zero-sum vector $x \in \mathbb{Z}^n$ ($\sum_i x_i = 0$),
     $$x^\top (-D_S) x = 2 \left(\sum_{i \in S} x_i\right)^2 \ge 0$$
     (equivalently $\sum_{i,j} x_i x_j d_S(i,j) = -2 (\sum_{i\in S} x_i)^2 \le 0$!).
   - Verify this exact identity across ALL $2^n$ cuts for $n = 4, 5, 6$ on deterministic integer zero-sum vectors AND symbolically!
   - Construct the exact $\frac{1}{2} H_4$ Hadamard sparse-cut metric on $4$ vertices (from rows of $H_4$, pairwise Hamming distance $2$, scaled by $1/2$ -> unit cut metric $K_4$ with cut-cone decomposition $\sum_{|S|=2} w_S d_S$ with $w_S = 1/2$ across the 3 balanced 2-vs-2 cuts!) AND contrast with a **non-$\ell_1$ / non-cut-cone metric** (the classic $K_{2,3}$ shortest-path metric on 5 vertices!) violating the pentagonal $(1,1,-1,-1,-1)$ hypermetric inequality $\sum_{i,j} b_i b_j d(i,j) \le 0$ (`b = (1, 1, -1, -1, -1)` gives $+2 > 0$!!), proving exact separation between general metrics, CND metrics, and the $\ell_1$ cut cone!

4. **Pillar 4 — Ternary Trifference Tetracode Rank-2 $\mathbb{F}_2^2$-Subspace 4th-Moment Bound (`8208 <= 36864`):**
   - Let $C_4 \subset \mathbb{F}_3^4$ be the `[4, 2, 3]_3` ternary tetracode (`9` codewords, minimum Hamming distance `3`, pairwise distinct in `>=3` coordinates; generated by `(1,0,1,1)` and `(0,1,1,2)` over $\mathbb{F}_3$).
   - Verify **exact trifference** of $C_4$: for EVERY triple of distinct codewords $(u, v, w) \in C_4^3$, there exists a coordinate $j \in \{0,1,2,3\}$ where $\{u_j, v_j, w_j\} = \{0, 1, 2\}$ (all `9*8*7 = 504` ordered triples / `84` unordered triples!).
   - Compute exact ternary Fourier / character moments AND exact Hamming-distance / rank-2 $\mathbb{F}_2^2$ or $\mathbb{F}_3^2$ subspace 4th-moment statistics of $C_4$, specifically checking the exact integer ratio `8208 <= 36864` (check both the exact combinatorial definition on $C_4$ / binary-coded coordinates / 4-tuple indicator sums — if `8208` arises from a specific projection/subspace sum, compute and verify the exact formula honestly; report exact counts without inventing anything!).

5. **Pillar 5 — Exact $\mathbb{F}_3^*$ $4 \times 4$ Grid Multiplicative Parity Obstruction ($1 \not\equiv 2 \pmod 3$):**
   - Over $\mathbb{F}_3^* = \{1, 2\} \cong \{\pm 1\}$, any rank-1 / separable $m \times n$ sign-grid $M_{ij} = r_i c_j \pmod 3$ has every $2\times 2$ sub-product $M_{i_1 j_1} M_{i_2 j_2} \equiv M_{i_1 j_2} M_{i_2 j_1} \pmod 3$ and total row-product = total column-product $\pmod 3$: $\prod_i (\prod_j M_{ij}) \equiv \prod_j (\prod_i M_{ij}) \pmod 3$.
   - Certify the exact **$4 \times 4$ $\mathbb{F}_3^*$ grid obstruction**: if row products are constrained to $(1, 1, 1, 1)$ ($\prod = 1 \pmod 3$) while column products are constrained to $(2, 1, 1, 1)$ ($\prod = 2 \pmod 3$), NO assignment $M \in (\mathbb{F}_3^*)^{4 \times 4}$ exists (exhaustive over small grids + universal algebraic product obstruction $1 \not\equiv 2 \pmod 3$!), AND certify the exact rank / $2\times 2$ determinant obstruction for non-separable $\mathbb{F}_3^*$ grids!

### Verification Gate
Run `verify_collab_radon_hull_cut_braid.py` under all three isolated modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical SHA-256 of `COLLAB_RADON_HULL_CUT_BRAID_CERT.json` and `all_checks_passed: true`, verify `"$HOME/.local/bin/aletheia" audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_radon_hull_cut_braid/` returns `PASS` with `0` leaks, `0` bare asserts, `0` unseeded RNG warnings, and write a compact receipt (`<=12` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_radon_hull_cut_braid_receipt.txt`.
