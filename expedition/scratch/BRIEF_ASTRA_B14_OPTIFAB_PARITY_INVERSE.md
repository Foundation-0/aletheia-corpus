# Astra Build 14 (`PRODUCTION_SYSTEM`): `aska-physical/optifab` — $SO(3)$-Equivariant Multi-Cell Bloch-Parity-Safe Inverse Design Engine

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on aska-physical/optifab (feat/multicell-parity-safe-inverse) delivering an SO(3)-equivariant multi-cell Bloch-parity-safe inverse metamaterial/lattice optimizer (Python + C11 kernel with exact adjoint gradients and exact Sylvester LDL^T / exact-Q release verification) that quantifies the Goodhart multi-cell buckling trap of single-cell inverse optimizers, benchmarks a 4-arm ablation (Cartesian vs SO(3) radial-Gram preconditioner x single-cell vs multi-cell Bloch barrier) across 120 randomized targets, tests whether 2-phase parity barriers still leak k=pi/2 4-cell modes, and verifies exact SO(3) equivariance, 0/N false-stable release, and C11 throughput.
WHY_FRONTIER_ULTRA: Single-unit stability checks fail on 18-65% of random multi-bay/multi-cell structures, and gradient-based inverse optimizers actively Goodhart single-cell screens by pushing prestress and bar areas right into the multi-cell alternating-phase instability basin; designing a differentiable Bloch-sector stability barrier braided with SO(3)-equivariant radial-Gram preconditioning, exact adjoint sensitivities, intermediate k=pi/2 leakage tests, and exact Sylvester release verification in portable C11 demands deep mechanics, spectral optimization, and numerical linear algebra.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean recodification, zero standalone certificate repos, zero duplicate PRs; directly braids our SO(3)-equivariant optimization engine with multi-cell parity stability into a tangible, falsifiable inverse-design tool with 120-target empirical ablations and adversarial wavevector tests.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/optifab-parity-inverse` on branch `feat/multicell-parity-safe-inverse` off `origin/main` (`aska-physical/optifab`).
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, peak RAM strictly `< 1.5 GiB`, total test + benchmark runtime `< 60s`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`, portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/docs/comments.
- **Inspect Existing Code First:** Read `README.md`, `optifab/`, `verify.py`, `verify_guards.py`, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/optifab-parity-inverse` so your new inverse-design module integrates seamlessly with existing `optifab` conventions, `SO(3)` radial-Gram / Caelis operators if present, and existing CI workflows.

## Core Scientific & Engineering Deliverables

### 1. Differentiable Multi-Cell Prestressed Lattice Physics & Exact Bloch-Sector Stiffness Engine (Python + C11)
Implement a physically grounded periodic prestressed 3D (or 2D/3D general) pin-jointed truss/metamaterial unit-cell model where design variables include member cross-sectional areas / stiffnesses $a_e > 0$ and self-stress / prestress amplitudes $t_e$ (or bar tensions parameterized on the exact equilibrium nullspace so every iterate stays in exact static equilibrium!):
- **Exact Bloch Dynamical / Tangent Stiffness Matrices $K(k)$:** Assemble both material stiffness $K_M(k)$ and geometric prestress stiffness $K_G(k)$ for Bloch wavevectors $k \in \{0, \pi\}^d$ (all $2^d$ parity-doubling sectors matching exact `2×2×2` supercell assembly!) AND extended intermediate wavevectors $k \in \{0, \pm \pi/2, \pi\}^d$ (matching exact `4`-cell supercell assembly!).
- **Independent Oracle Equivalence Test:** Prove numerically (`< 1e-12`) AND on exact rational witnesses (`fractions.Fraction` exact Sylvester $LDL^\top$ inertia!) that block-diagonalizing the explicit `2×2×2` (and `4`-cell) supercell tangent stiffness matrix matches the Bloch-sector $K(k)$ inertia spectrum identically.
- **Exact Adjoint Gradients:** Derive and implement analytical sensitivities $\nabla_\theta \mathcal{J}$ and $\nabla_\theta \Phi_{\mathrm{Bloch}}$ (smooth log-det / soft-min eigenvalue barrier over all active Bloch sectors) and verify against central finite differences to `< 1e-7` relative error across randomized designs.
- **Portable C11 Fast Kernel:** Implement the inner Bloch assembly + Hermitian/real Cholesky/Sylvester inertia + barrier-value & gradient evaluation in strict C11 (`-O3 -Wall -Wextra -Werror -pedantic`, ASan/UBSan clean) with ctypes wrapper, matching Python to `< 1e-12`.

### 2. The Goodhart Multi-Cell Buckling Trap & 4-Arm Inverse-Design Benchmark (`120` Randomized Targets)
Design an inverse-design task (minimizing structural mass + target anisotropic compliance / stiffness matching under randomized 3D target load tensors / compliance directions, subject to exact static equilibrium and stability):
- Run **`120` held-out randomized targets** across **4 controlled optimization arms** (matched budgets, identical initializations and convergence tolerances):
  1. **Arm 1 — Cartesian Single-Cell:** Standard coordinate-frame gradient/L-BFGS optimizer enforcing only single-cell ($k=0$) stability.
  2. **Arm 2 — $SO(3)$-Equivariant Radial-Gram Single-Cell:** Same single-cell stability constraint, using an $SO(3)$-invariant radial-Gram preconditioner (eliminating coordinate-frame anisotropy!).
  3. **Arm 3 — Cartesian + Multi-Cell Bloch-Parity Barrier:** Adds the differentiable multi-cell stability barrier over nontrivial Bloch sectors, using Cartesian coordinates.
  4. **Arm 4 — Full Braided $SO(3)$-Equivariant + Multi-Cell Bloch-Safe Optimizer:** Combines BOTH the $SO(3)$-invariant radial-Gram preconditioner AND the multi-cell Bloch stability barrier + exact Sylvester release gate!
- **Adversarial Intermediate-Wavevector Sub-Ablation (`k = pi/2` Leakage Test):**
  Compare a **2-phase parity-only barrier** ($k \in \{0, \pi\}^d$) against a **4-phase Bloch barrier** ($k \in \{0, \pi/2, \pi\}^d$): explicitly test whether gradient optimization can Goodhart past the 2-phase parity barrier into a 4-cell ($k = \pi/2$) buckling instability! Report the exact count of `k = pi/2` leaks (and explicit rational witness if found, or honest `0/120` if the geometry's worst mode always sits at the zone boundary!).

### 3. Exact Verification Metrics & Honest Kill Gates
Measure and report cleanly:
1. **Goodhart Buckling Rate:** Exact fraction of Arms 1 & 2 converged outputs that pass single-cell screening ($k=0$ PD) yet FAIL exact multi-cell supercell Sylvester stability (`n/120`).
2. **Release Safety:** Exact false-stable release rate of Arm 4 (`0/120` target) verified by independent full supercell NumPy/SciPy eigensolve AND exact-$\mathbb{Q}$ Sylvester $LDL^\top$ inertia on representative certified & adversarial witnesses.
3. **$SO(3)$ Equivariance Audit:** Rotate target load tensors / frames by `>= 24` random Haar $R \in SO(3)$ matrices and measure exact objective & trajectory rotation defect (`max |J(R·target) - J(target)|`) across all 4 arms (verifying Arms 2 & 4 hit machine precision `<= 1e-11` vs Cartesian Arms 1 & 3!).
4. **Pareto Mass / Compliance Overhead:** Exact median and p95 objective difference between feasible multi-cell-safe designs (Arm 4) and naive single-cell designs (Arm 1) — report honestly!
5. **Throughput & Preconditioning Speedup:** Iteration counts to target tolerance + C11 vs Python evaluation & optimization throughput (`designs/s` and `ms/design`), peak RSS (`< 1.5 GiB`).
6. **Honest Verdict:** Report `WIN` on each axis ONLY where backed by exact numbers; clearly flag any regime where $SO(3)$ preconditioning gives no speedup or where the 2-phase barrier already suffices.

## Shipping & Verification Checklist
1. Preserve all existing `optifab` tests and verify scripts; add comprehensive tests covering Bloch-supercell equivalence, exact-$\mathbb{Q}$ Sylvester witness, adjoint gradient finite-difference parity, $SO(3)$ rotation invariance, 4-arm benchmark determinism, and C11/Python parity across all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
2. C11 compiles & passes cleanly under `-O3 -Wall -Wextra -Werror -pedantic` AND `-fsanitize=address,undefined`.
3. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Commit cleanly (1 commit on `feat/multicell-parity-safe-inverse`), push to `origin`, open **ONE condensed PR** on `aska-physical/optifab` with clear natural prose and exact benchmark tables, and verify **GitHub CI checks PASS**!
5. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B14_OPTIFAB_PARITY_INVERSE_DEC12.md` with PR URL, commit SHA, CI run URL, 4-arm table, `k=pi/2` leakage result, $SO(3)$ defect numbers, exact-$\mathbb{Q}$ witness, C11 throughput, peak RSS, and verification pass summary.
