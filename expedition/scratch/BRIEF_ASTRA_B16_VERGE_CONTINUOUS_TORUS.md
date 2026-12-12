# Astra Build 16 (`PRODUCTION_SYSTEM`): `Foundation-0/verge#14` — Continuous Brillouin Torus $\mathbb{T}^d$ Exact All-Supercell Stability Compiler (Interval-Weyl B&B + Fejér–Riesz Gram-SOS)

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Foundation-0/verge PR #14 (feat/multicell-prestress-stability) delivering an exact continuous Brillouin torus T^d = [-pi, pi]^d all-supercell stability compiler (proving K(k) > 0 for ALL real wavevectors k in T^d and therefore ALL finite N1 x N2 x N3 supercells simultaneously): (1) explicit rational counterexample lattices that pass ALL 1-, 2-, 3-, and 4-cell supercell checks yet buckle at incommensurate/higher-period wavevectors k* in (0, pi)^d, (2) a portable C11 Certified Interval-Weyl Branch-and-Bound certifier over T^d with exact-Q shifted Sylvester leaf certificates, (3) an independent Exact Trigonometric Fejer-Riesz Gram-Matrix SOS certifier proving universal T^d positivity in a single finite rational LDL^T check, and (4) a 500-lattice frustrated-prestress benchmark comparing 1/2/3/4-cell screens vs both continuous-T^d compilers.
WHY_FRONTIER_ULTRA: Single-cell checks miss 18-65% of multi-cell collapses and even 2-phase parity barriers leak 45.8% of inverse-designed structures into k=pi/2 4-cell buckling; closing the infinite supercell hierarchy (N = 1, 2, 3, 4, 5, 6, 8, ... to infinity) in finite milliseconds without ever missing an incommensurate wavevector requires exact trigonometric Hermitian matrix polynomial analysis, Lipschitz/Weyl spectral box pruning, matrix Fejer-Riesz Gram-lift SOS certificates, exact rational Sylvester inertia, and strict C11 numerical verification.
ANTI_ROTE_CONFIRMATION: Zero rote textbook Lean codification, zero standalone certificate repos, zero duplicate PRs (updates existing open PR #14 in place); closes the fundamental finite-supercell blind spot of periodic mechanics with falsifiable counterexamples and dual independent continuous-torus compilers.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/verge-stability` on existing open PR branch `feat/multicell-prestress-stability` ([Foundation-0/verge#14](https://github.com/Foundation-0/verge/pull/14)). Update PR #14 IN PLACE — do NOT open a new PR!
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, peak RAM strictly `< 1.5 GiB`, full test + benchmark runtime `< 60s`.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/docs/code.
- **Inspect Existing PR #14 First:** Read existing modules, C11 files, Lean files (if any), tests, and CI workflows in `[REDACTED_SECRET:unix_home_path]/Projects/verge-stability` so the continuous-torus compiler builds directly on PR #14's exact-$\mathbb{Q}$ Sylvester / Bloch foundations without breaking any existing test or Lean check!

## Core Mathematical & Engineering Deliverables

### 1. Breaking Finite Supercells: Explicit `1/2/3/4`-Cell-Safe, Incommensurate-Unstable Lattices
Build a physically grounded periodic prestressed lattice family with competing nearest-neighbor ($r=1$) and next-nearest-neighbor / diagonal ($r=2$ or $r=3$) bar couplings (the elastic-prestress analog of frustrated ANNNI crystals) whose Bloch tangent stiffness is an exact trigonometric Hermitian matrix polynomial:
$$K(k) = K_0 + \sum_{r \in \mathcal{R}^+} \left( A_r \cos(k \cdot r) + B_r \sin(k \cdot r) \right), \quad k \in \mathbb{T}^d = [-\pi, \pi]^d.$$
- **Explicit Exact-$\mathbb{Q}$ Counterexample Witness(es):** Construct and verify an explicit rational-parameter prestressed lattice that passes **ALL** `1`, `2`, `3`, AND `4`-cell supercell exact Sylvester inertia checks (`100%` positive definite on every wavevector $k \in \{0, \pi/2, 2\pi/3, \pi\}^d$!), **YET** has strictly negative minimum eigenvalue $\lambda_{\min}(K(k^*)) < 0$ at an interior / higher-period wavevector $k^* \in (0, \pi)^d$ (e.g., $k^* = \pi/3$ [`6`-cell], $k^* = 2\pi/5$ [`5`-cell], or $k^* = \pi/4$ [`8`-cell] — AND explicitly check an irrational interior minimum where $\cos(k^*) \in \mathbb{Q} \setminus \{0, \pm 1/2, \pm 1\}$!) verified by an explicit rational test vector $v$ giving exact $v^* K(k^*) v < 0$ and exact negative supercell Rayleigh quotient $u^\top K_{\mathrm{super}} u < 0$!
- **Also Cross-Check Build 5 (`verge#14`) & Build 14 (`optifab#33`) Families:** Test whether PR #14's existing prestressed lattice family (nearest-neighbor only vs next-nearest-neighbor) can have interior minima outside $\{0, \pi\}^d$ or $\{0, \pi/2, \pi\}^d$ — prove mathematically/empirically which geometries are zone-boundary-exact vs which have interior incommensurate instabilities!

### 2. Dual Independent Continuous-Torus $\mathbb{T}^d$ All-Supercell Compilers (Python + C11 + Exact-$\mathbb{Q}$)
Implement TWO zero-shared-code continuous-$\mathbb{T}^d$ certifiers that certify $\forall k \in [-\pi, \pi]^d,\; K(k) \succ 0$ (implying **every** $N_1 \times \dots \times N_d$ supercell is strictly stable for ALL $N_i \in \mathbb{N}$!) OR return an exact destabilizing wavevector $k^*$ and minimal failing supercell period $N^*$:
1. **Compiler A — Certified Interval-Weyl Branch-and-Bound over $\mathbb{T}^d$ (Portable C11 + Exact-$\mathbb{Q}$ Leaf Replay):**
   - Exploit Hermitian inversion symmetry $K(-k) = \overline{K(k)}$ (cutting the torus in half!).
   - On each axis-aligned box $B = \prod_j [c_j - h_j, c_j + h_j]$, compute a provably sound upper bound on the spectral perturbation $\sup_{k \in B} \|K(k) - K(c)\|_2 \le \Delta(B)$ via exact trigonometric interval bounds + Frobenius/operator norms of $A_r, B_r$ (verified against dense sampling and exact rational inequalities!).
   - Prune box $B$ if and only if $K(c) - (\Delta(B) + \delta_{\mathrm{round}}) I \succ 0$ (with conservative IEEE-754 rounding slack in C11, PLUS an independent **exact-$\mathbb{Q}$ `fractions.Fraction` shifted Sylvester $LDL^\top$ certificate replayer** that re-verifies the entire pruned partition tree in exact rational arithmetic with zero floating-point trust!).
   - If any sample point $c$ yields $K(c) \not\succ 0$, terminate immediately with the exact failing wavevector $k^*$ (snapped to a nearby rational multiple of $\pi$, $2\pi m / N^*$, yielding an exact finite supercell counterexample!).
   - Implement the core B&B engine in strict portable C11 (`-O3 -Wall -Wextra -Werror -pedantic`, ASan/UBSan clean) with ctypes wrapper.
2. **Compiler B — Independent Matrix Trigonometric Fejér–Riesz Gram-Matrix SOS Certifier (1D Exact + Multi-D Trigonometric Gram Lift):**
   - For a trigonometric Hermitian matrix polynomial $K(k) = \sum_{r} C_r e^{i k \cdot r}$ with support $S$, find an explicit positive-definite Hermitian Gram matrix $Q \succ 0$ on monomials $\Phi(e^{ik})$ such that:
     $$K(k) - \varepsilon I \equiv \Phi(e^{ik})^* Q \Phi(e^{ik}) \quad \forall k \in \mathbb{T}^d$$
     (comparing matched harmonic coefficients identically!).
   - Once constructed numerically (via compact projected alternating projections / Dykstra / spectral-factorization / small-SDP solver in pure NumPy/C11 with zero heavy external SDP dependencies), **rationalize $Q$ into exact `fractions.Fraction`** and verify TWO exact-$\mathbb{Q}$ conditions:
     1. Exact coefficient match $\sum_{p-q=r} Q_{p,q} = C_r - \varepsilon I \delta_{r,0}$ (exact rational equality!).
     2. Exact rational Hermitian $LDL^\top$ Sylvester inertia of $Q$ has `0` negative and `0` zero eigenvalues!
   - **Profound Guarantee:** A SINGLE finite exact-$\mathbb{Q}$ $LDL^\top$ factorization of $Q$ proves $K(k) \succeq \varepsilon I$ for **EVERY $k \in \mathbb{T}^d$ and EVERY supercell size $N \in \mathbb{N}^d$ simultaneously** — ZERO subdivisions!
   - **Honest Tightness Comparison:** Compare Compiler A (C11 Interval-Weyl B&B) vs Compiler B (Fejér–Riesz Gram-SOS at degree $d_G = 1, 2$): report exact sharpness gap as stiffness approaches $k_{\mathrm{crit}}$, exact runtime (`ms/lattice`), exact certificate bytes, and honest obstructions (e.g., where 1D Fejér–Riesz is exact vs where multi-D degree-$1$ Gram-SOS has a strictly positive tightness gap requiring degree $2$ or B&B, and where B&B box count grows near $\lambda_{\min} \to 0$!).

### 3. Controlled `500`-Lattice Frustrated-Prestress Benchmark
Generate `500` physically valid frustrated multi-range prestressed lattices (all passing single-cell $k=0$ stability):
- Screen all `500` with:
  1. Single-cell ($1$-cell)
  2. `2`-cell parity doubling ($k \in \{0, \pi\}^d$)
  3. `3`-cell ($k \in \{0, 2\pi/3\}^d$)
  4. `4`-cell ($k \in \{0, \pi/2, \pi\}^d$)
  5. **Compiler A (C11 Continuous-$\mathbb{T}^d$ Interval-Weyl B&B + Exact-$\mathbb{Q}$ Replay)**
  6. **Compiler B (Exact-$\mathbb{Q}$ Trigonometric Fejér–Riesz Gram-SOS)**
- Report exact counts:
  - False-stable rates of `1`-cell, `2`-cell, `3`-cell, AND `4`-cell screens (specifically highlighting how many lattices pass **ALL of `1, 2, 3, AND 4`-cell checks** yet buckle on $\mathbb{T}^d$!).
  - **`0/500` false-stable releases** for BOTH Compiler A and Compiler B (verified against dense Brillouin-zone eigensolve oracle + exact supercell checks!).
  - Exact median & p95 latency (`ms/lattice`) of C11 Compiler A vs Python Compiler A vs Compiler B, plus exact-$\mathbb{Q}$ replay rate (`100%` of certified lattices!).
  - Exact distribution of minimal failing supercell period $N^*$ across the lattices missed by `4`-cell screening!

## Shipping & Verification Checklist
1. Preserve ALL existing PR #14 code, Lean proofs, C11 libraries, and tests; add comprehensive unit + integration tests for the `1/2/3/4`-cell-safe counterexample witness, C11 Interval-Weyl B&B soundness & exact-$\mathbb{Q}$ tree replay, Fejér–Riesz Gram-SOS exact coefficient + $LDL^\top$ certificate verification, and 500-lattice determinism across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
2. Verify C11 compiles & passes cleanly under `-O3 -Wall -Wextra -Werror -pedantic` and `-fsanitize=address,undefined` (and existing Lean verification still passes cleanly if present!).
3. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Push cleanly to existing `origin/feat/multicell-prestress-stability` (updating **PR #14** in place), post a concise natural technical update comment on PR #14 with the continuous-$\mathbb{T}^d$ benchmark table and exact `1/2/3/4`-cell-safe counterexample witness, and verify **ALL GitHub CI checks PASS**!
5. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B16_VERGE_CONTINUOUS_TORUS_DEC12.md` with PR #14 URL, new commit SHA, CI status URL, the `1/2/3/4`-cell-safe exact-$\mathbb{Q}$ witness, 500-lattice false-stable comparison table (`1/2/3/4`-cell vs Compiler A vs Compiler B), exact Gram-SOS vs B&B tightness & latency numbers, peak RSS, and verification pass summary.
