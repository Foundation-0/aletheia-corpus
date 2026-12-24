# Brand-New Public Repository Task: `Foundation-0/number-geometry-minkowski-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6c-number-geometry-minkowski-certs`
(target GitHub repo: `Foundation-0/number-geometry-minkowski-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Geometry of Numbers, Minkowski convex-body & successive-minima theorems, unimodular lattice reduction ($A_2, A_3, D_4, E_6, E_7, E_8$), and exact lattice-point Ehrhart/Pick obstructions**:
1. **Exact-$\mathbb{Z}/\mathbb{Q}$ Unimodular Basis Reduction (Lagrange–Gauss, LLL, HKZ / Korkine–Zolotarev) Certificates:**
   - Certify exact unimodular transformations $B' = B U$ with explicit integer inverse $U U^{-1} = I$ ($\det U = \pm 1$), exact rational Gram–Schmidt coefficients $\mu_{ij} \in \mathbb{Q}$ and squared norms $B_i^* \in \mathbb{Q}_{>0}$ (zero floating point!), exact size-reduction ($|\mu_{ij}| \le 1/2$) and Lovász conditions ($\delta B_{k-1}^* \le B_k^* + \mu_{k,k-1}^2 B_{k-1}^*$, $\delta = 3/4$ and $\delta = 99/100$).
   - Certify exact Hermite-constant extremal lattices **$A_2$ ($\gamma_2^2 = 4/3$), $A_3/D_3$ ($\gamma_3^3 = 2$), $D_4$ ($\gamma_4^4 = 4$), $E_6$ ($\gamma_6^6 = 64/3$), $E_7$ ($\gamma_7^7 = 64$), and $E_8$ ($\gamma_8^8 = 256$)** via exact integer Gram matrices, determinant ($\det G$), kissing-number shell vectors (`6, 12, 24, 72, 126, 240` minimal vectors verified explicitly!), and exact dual-lattice packing densities!
2. **Exact-$\mathbb{Q}$ Minkowski Convex-Body, Successive Minima & Voronoi Relevance Certificates:**
   - Certify Minkowski's first theorem ($\operatorname{vol}(K) > 2^n \det(\Lambda)$ guarantees nonzero $v \in \Lambda \cap K$) with explicit tight boundary obstructions (open hypercube $(-1,1)^n$ of volume $2^n$ containing zero nonzero lattice points!) and explicit witness points for strict $> 2^n$.
   - Certify exact **Voronoi relevant vectors** (Voronoi's theorem: $v \in \Lambda \setminus \{0\}$ is Voronoi-relevant iff $\pm v$ are the unique shortest vectors in their coset $v + 2\Lambda$) for $A_2, D_3, D_4$ and exact **Pick's theorem vs 3D Reeve-simplex obstruction** (proving $V = I + B/2 - 1$ holds for all tested 2D lattice polygons while the 3D Reeve tetrahedron $\operatorname{conv}\{(0,0,0),(1,0,0),(0,1,0),(1,1,r)\}$ has identical $I=0, B=4$ for arbitrary $r \ge 1$ yet volume $r/6$, certifying exact Ehrhart polynomial $L_r(t)$!).
3. **Floating-Point Failure Contrasts (Gram–Schmidt / LLL Collapse):**
   - Construct explicit high-condition-number / Goldstein–Mayer / knapsack-style integer lattice bases where `binary64` Gram–Schmidt or LLL loses orthogonality, violates size-reduction, or misses the true short vector $v_{\min}$, while exact-$\mathbb{Q}$ LLL/HKZ recovers the exact unimodular certificate and short vector.
4. **Bit-Exact C11/SIMD Exact Integer Gram-Form & Short-Vector Enumeration / Babai Screening Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact `int64` lattice-shell quadratic-form evaluator $q(z) = z^\top G z$ & kissing-shell / Voronoi-coset verifier in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across all root-lattice shells (including `E_8`'s `240` roots + `2,160` norm-4 vectors and dense batch screening), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-unimodular $|\det U| = 2$ sublattice forgery, Lovász-violating basis, non-Voronoi-relevant vector with coset shorter witness, 3D Reeve obstruction to Pick's formula).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Hermite/kissing/Voronoi/Reeve/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6C_NUMBER_GEOMETRY_MINKOWSKI_CERTS_DEC11.md`
