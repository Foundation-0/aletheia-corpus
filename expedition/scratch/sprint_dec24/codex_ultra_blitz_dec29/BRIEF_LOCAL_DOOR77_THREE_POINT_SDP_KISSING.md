# Frontier Breakthrough Brief: Zero-Float 3-Point Harmonic Semidefinite Programming (Bachoc-Vallentin) Upper Bounds on Kissing Numbers & Spherical Codes, Plus High-Dimension Packing / Kissing Lower Bounds

## Scientific Mission
High-dimensional sphere packing, kissing numbers $\tau_d$, and spherical codes $A(d, \theta)$ govern error-correcting capacity, optimal quantization, lattice cryptography, and geometric physics. While 2-point Delsarte linear programming gives sharp bounds in $d \in \{2, 8, 24\}$, **3-point harmonic semidefinite programming (Bachoc–Vallentin 2008, Mittelmann–Vallentin 2010, Machado–Oliveira 2018, Ganzhinov 2022, Cohn–de Laat–Salmon 2024)** uses exact zonal Jacobi/Gegenbauer matrix polynomials $S_k^d(u, v, t)$ to cut dramatic gaps off kissing numbers $\tau_d$ ($d = 5..23$) and spherical codes $A(d, \theta)$ ($d = 3..24$).

Your mission is to build a **100% zero-float, exact-rational 3-point SDP dual verifier (`LDL^T` rational Cholesky + exact multivariate SOS / interval-certified positivity over the feasible spherical-triangle region)** hunting **strict `N1` upper-bound reductions** on kissing numbers $\tau_d$ and spherical codes $A(d, \theta)$ against live published tables, paired with exact high-dimensional kissing/packing constructions and pure-`Init` Lean `4.37.1` formalization!

Write all new code, certificates, proofs, and reports strictly inside your current working directory (`door77_three_point_sdp_kissing/`).

## Three High-Impact Pillars

### Pillar A — Exact Zero-Float 3-Point Bachoc–Vallentin Harmonic SDP Upper Bounds on Kissing Numbers $\tau_d$ & Spherical Codes $A(d, \theta)$
1. **Fetch Live Public Comparators:** Retrieve current public upper-bound tables (recording exact URLs & UTC timestamps) from:
   - Henry Cohn's / Sloane's kissing-number & spherical-codes upper-bound tables (e.g., `https://spherical-codes.org`, `https://cohn.mit.edu/kissing-numbers`, Mittelmann–Vallentin 2010 `arXiv:0902.1105`, Machado–Oliveira 2018 `arXiv:1609.05167`, Cohn–de Laat–Salmon 2024 `arXiv:2206.15373` if reachable).
   - Pin the exact best published upper bounds for $\tau_d$ ($d = 3..24$) AND canonical spherical-code angles $\theta \in \{\pi/3, \pi/4, \pi/5, \arccos(1/3), \arccos(1/4), \arccos(1/5), \arccos(2/5), \arccos(3/5), \dots\}$ across $d = 3..16$ (especially open gaps where the literature only published low-degree 3-point bounds $d_{\max} \le 10$ or `12`, OR spherical-code angles where no 3-point bound was published at all — only Delsarte 2-point LP!).
2. **High-Degree 3-Point Harmonic SDP Solver (C++17 / Python Floating-Point Discovery -> 100% ZERO-FLOAT Rational Dual Certification!):**
   - Implement the exact Bachoc–Vallentin zonal matrices $Y_k^d(u, v, t)$ (and $S_k^d(u, v, t) = \frac{1}{6}\sum_{\sigma \in S_3} Y_k^d(\sigma(u, v, t))$ symmetrized over $S_3$) in exact rational polynomial arithmetic $\mathbb{Q}[u, v, t]$!
   - Solve the high-degree 3-point SDP (`deg = 12, 14, 16, 18+`) numerically (e.g., via custom C++17 interior-point / ADMM / spectral-bundle SDP solver or available Python/scipy/cvxopt tools — CPU-only!) to discover tight dual matrices $F_k \succeq 0$ and univariate polynomial $f(t)$ such that:
     $$1 + f(u) + f(v) + f(t) + \sum_{k=0}^{d_{\max}} \langle F_k, S_k^d(u, v, t) \rangle \le 0 \quad \text{on } \Delta_\theta = \{(u,v,t) \in [-1, \cos\theta]^3 : 1 + 2uvt - u^2 - v^2 - t^2 \ge 0\}$$
     and $f(t) \le 0$ on $[-1, \cos\theta]$ (or the exact strengthened Bachoc–Vallentin / Mittelmann–Vallentin inequality for $A(d, \theta)$!).
   - **100% ZERO-FLOAT Certification:** Convert the dual matrices $F_k$ to exact rational matrices, prove **$F_k \succeq 0$ via exact rational $LDL^T$ with strictly positive pivots**, AND certify **pointwise nonpositivity on the compact semialgebraic triangle $\Delta_\theta$** via EITHER:
     - (a) Exact rational Positivstellensatz SOS decomposition $-P(u,v,t) = \sigma_0 + \sigma_1(1 + 2uvt - u^2 - v^2 - t^2) + \sum \sigma_i (c - u)(u + 1) + \dots$ with exact rational $LDL^T$-certified Gram matrices, OR
     - (b) Exact rational Bernstein / dyadic-box branch-and-bound enclosure proving $\max_{\Delta_\theta} P(u,v,t) < 0$ (zero floats anywhere!).
   - **Target:**
     1. Reproduce exact zero-float 3-point kissing-number certificates for $d = 4$ ($\tau_4 = 24$!), $d = 5..12+$ (`N0` exact zero-float replays where published bounds are matched).
     2. Hunt **strict `N1` upper-bound reductions** across:
        - Open kissing numbers $\tau_d$ ($d = 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, \dots$), AND
        - **Spherical code upper bounds $A(d, \theta)$** across $d = 4..16$ and rational cosine thresholds $\cos\theta \in \{1/2, 1/3, 1/4, 1/5, 2/5, 3/5, 2/3, 3/4, \cos(\pi/4), \cos(\pi/5), \dots\}$ (including directly bracketing our own record spherical codes from `spherical-codes.org` comparators!), targeting **10–25+ strict `N1` upper-bound cuts**!

### Pillar B — Exact Algebraic High-Dimension Kissing & Non-Lattice Packing Configurations ($d = 9..24$)
- Construct and exact-verify (zero floats — pure integer / quadratic-field coordinates!) canonical and improved kissing / spherical-code configurations in $d = 9, 10, 11, 12, 13, 14, 15, 16, 17..23$ (such as Best's $P_{10c}$ `40` in $d=10$, Leech–Sloane $P_{11a}$ `566` / `582` / `593` in $d=11$, Coxeter–Todd $K_{12}$ `756`, $P_{13a}$ `1154`, $\Lambda_{16}$ `4320`, and binary constant-weight / Leech-section code lift constructions — checking whether any non-lattice union-of-shells or code-lift construction strictly beats the published kissing lower bound $\tau_d$ in any open dimension $d \in \{9..23\}$!). Honestly report `N1` if any new lower bound beats the live table, `N0` for exact replays, and `OBSTRUCTION` for proved shell-class limits!

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `ThreePointSDPKissing.lean`
- Write a completely self-contained pure-`Init` Lean `4.37.1` module `ThreePointSDPKissing.lean` (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib`; compile cleanly if feasible or mark `uncompiled_source` honestly).
- Formalize:
  1. Exact **3-Point Averaging / Bachoc–Vallentin Master Inequality** over finite point sets $C \subset S^{d-1}$: given a symmetric 3-point kernel $K(x, y, z)$ with $\sum_{x, y, z \in C} K(x, y, z) \ge 0$ (sum-of-squares / PSD Gram property) and pointwise upper bound on distinct triples $(x, y, z)$, prove the exact rational upper bound on $|C|$!
  2. Exact **Rational $LDL^T$ Positive-Semidefiniteness Theorem**: if $M = L D L^T$ with diagonal entries $D_{ii} \ge 0$, then $v^T M v = \sum_i D_{ii} (L^T v)_i^2 \ge 0$ for every rational vector $v$!
  3. Exact **3-Point Spherical Triangle Gram Determinant** identity $\det G(x, y, z) = 1 + 2uvt - u^2 - v^2 - t^2 \ge 0$ for unit vectors!

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_3pt_sdp_exact.py` and `run_r4_all.py` using Python standard library only (`int`, `fractions.Fraction`, `json`, `hashlib`), verifying EVERY single 3-point certificate from scratch with **ZERO floating-point operations**:
  1. Recompute the exact Gegenbauer/Jacobi zonal polynomials $S_k^d(u, v, t)$ over $\mathbb{Q}[u, v, t]$.
  2. Check exact $LDL^T$ factorization of every dual matrix $F_k$ (`D_{ii} > 0` strictly!).
  3. Check exact SOS polynomial identity OR exact rational interval/Bernstein nonpositivity over $\Delta_\theta$ and $[-1, \cos\theta]$, and confirm the exact integer ceiling $\lfloor B \rfloor$ strictly beats the cited comparator!
- **Strict 3x R4 Parity:** Run `run_r4_all.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical outputs and **ZERO bare `assert` statements** anywhere!
- **Adversarial Mutation Suite:** Reject 100% of negative $LDL^T$ pivots, tampered SOS coefficients, sign-flipped polynomial entries, shifted threshold cosines, and inflated ceiling claims across all 3 R4 modes.
- **No `.zip` archives or compiled binaries in results:** Store compact exact rational JSON certificates under `results/` with a verified `SHA256SUMS` manifest.
- **Honest Novelty & Clean Prose:** Tag `N1` ONLY for strict reductions against the named live published upper-bound tables (citing exact paper/URL/table value — never overclaiming worldwide priority!). Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR77_THREE_POINT_SDP_KISSING_REPORT.md` — concise, publication-grade summary with complete comparator tables ($\tau_d$ and $A(d, \theta)$), every `N1` upper/lower bound, exact dual certificate index, mutation audit, and Lean theorem index.
2. `run_r4_all.py`, `verify_3pt_sdp_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing every exact rational 3-point SDP dual certificate & algebraic configuration.
4. `ThreePointSDPKissing.lean` (pure-`Init` Lean `4.37.1`).
