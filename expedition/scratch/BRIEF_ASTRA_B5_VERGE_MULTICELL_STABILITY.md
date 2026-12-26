# Astra Build 5 (`FRONTIER_OPEN_PROBLEM`): Verge Exact-Q Multi-Cell Prestress & Bloch-Floquet Tangent-Stiffness Stability Compiler

VALUE_GATE_CATEGORY: FRONTIER_OPEN_PROBLEM
TANGIBLE_DELIVERABLE: One condensed PR on Foundation-0/verge (feat/multicell-prestress-stability) implementing an exact-Q tangent-stiffness (K_mat + K_geo) Sylvester/LDL^T inertia and multi-cell Bloch-Floquet buckling compiler that catches hidden multi-cell prestress instabilities invisible to first-order Maxwell equilibrium and single-cell unit tests, reproduces the exact F3 -1784/15 instability with its exact rational critical stiffness threshold, and certifies 500 adversarial truss and metamaterial lattices with zero false-stable releases.
WHY_FRONTIER_ULTRA: Bridging first-order Maxwell static equilibrium, second-order geometric prestress stiffness, exact rational Schur-complement/Sylvester inertia certification, and periodic multi-cell Bloch-Floquet instability detection (where single-cell and positive-mechanism-stress tests both pass while coupled multi-cell modes snap through) requires frontier computational mechanics, exact algebraic linear algebra, and adversarial counterexample synthesis.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; builds an executable physics stability compiler directly extending Foundation-0/verge that solves a concrete structural and metamaterial failure mode verified in direct checks.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/verge-stability` on fresh branch `feat/multicell-prestress-stability` off `origin/main` (`Foundation-0/verge`). Do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/verge` directly.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX GPU has Xid 119, NEVER invoke CUDA!), peak RAM strictly `< 1.5 GiB`, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`/`F9`), natural prose on PR/README/code.
- **Inspect Existing Code First:** Read `README.md`, `verge/`, `verge_phys_v2/`, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/verge-stability` so the new stability compiler integrates cleanly with existing `verge` architecture, conventions, and CI. Also consult `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_ASTRA_F9_RUT_BREAKOUT_HISTORIA_DEC12.md` for the exact `F3` stiffness `39/4` two-cell `-1784/15` model specification.

## Core Scientific & Engineering Deliverables
1. **Exact-$\mathbb{Q}$ Tangent-Stiffness & Schur/Sylvester Inertia Stability Verifier:**
   - First-order Maxwell static equilibrium ($A^\top s = 0$) and even positive prestress on first-order mechanisms ($u^\top K_{\mathrm{geo}}(s) u > 0$ on $\ker A$) **do NOT guarantee stability** when elastic compliance couples with prestress across cells!
   - Implement an exact rational (`fractions.Fraction` / exact integer fraction-free Bareiss or exact rational $LDL^\top$ / Schur-complement inertia engine, zero floating-point pivot sign flips!) computing the full tangent stiffness matrix $K_{\mathrm{tan}}(k, s) = K_{\mathrm{mat}}(k) + K_{\mathrm{geo}}(s)$ on the boundary-constrained subspace, returning:
     - Exact Sylvester inertia tuple `(n_pos, n_zero, n_neg)`,
     - Exact verdict (`CERTIFIED_STABLE`, `MARGINAL_MECHANISM`, `UNSTABLE_BUCKLING`),
     - For every `UNSTABLE_BUCKLING` case, an **explicit exact rational witness vector** $u \in \mathbb{Q}^n$ with certified exact negative quadratic form $u^\top K_{\mathrm{tan}} u < 0$ (independently verifiable in $O(\text{nnz})$ arithmetic!).
   - Include an exact rational bisection / Sturm-Sylvester solver computing the **exact critical stiffness threshold $k_{\mathrm{crit}} \in \mathbb{Q}$** (or tight exact rational bracket $[k_-, k_+]$ to `< 1e-12` if algebraic irrational!) separating prestress-stable from unstable regimes!

2. **Exact Reproduction & Deep Diagnosis of the Two-Cell `F3` `-1784/15` Instability:**
   - Reproduce the exact `F3` two-cell model at stiffness $k = 39/4$ giving exact quadratic energy **`-1784/15`** despite positive stress on single-cell/mechanism modes.
   - Compute the **exact critical stiffness boundary** $k_{\mathrm{crit}}$ for the two-cell `F3` model (showing exact rational certificates strictly below and strictly above $k_{\mathrm{crit}}$, plus checking whether `3`-cell or `4`-cell supercells lower or raise the critical threshold further — genuine new physics discovery!).

3. **Multi-Cell Bloch-Floquet Supercell Instability Scanner (Single-Cell Blind-Spot Quantification):**
   - Implement a periodic supercell builder (`1x1`, `2x1`, `1x2`, `2x2`, `3x1`, plus twisted/anti-periodic boundary sectors $q \in \{0, \pi, 2\pi/3\}$ via real-block Hermitian/exact-$\mathbb{Q}$ doubled representation where $\cos q, \sin q \in \mathbb{Q}$ or exact algebraic field!) for canonical 2D/3D pin-jointed structural and metamaterial lattices (Kagome, triangular-prestress, Warren truss, auxetic re-entrant, square-diagonal braced frames).
   - Run a deterministic **`500`-lattice adversarial & parametric study** quantifying:
     - **False-stable rate of Maxwell equilibrium + single-cell checks** (exact fraction of lattices that pass `1x1` stability + positive mechanism stress yet fail multi-cell `2x1`/`2x2` exact inertia!),
     - **False-stable certification rate of the new exact-$\mathbb{Q}$ multi-cell compiler:** MUST be **`0 / 500`** (with an independent brute-force / floating-point eigensolver cross-check verifying no unstable mode was missed on the tested supercell sectors!),
     - **Verification latency:** median & p95 exact-$\mathbb{Q}$ certification latency on realistic trusses/supercells (measure honestly on CPU, plus optimize exact pivot ordering/sparsity to keep verification fast!).

4. **Honest Obstruction Accounting & Condensed PR:**
   - Explicitly document any exact obstructions discovered (e.g., incommensurate-wavelength instabilities outside rational $q$-sectors, exact rational bit-growth ceiling on dense large supercells vs sparse nested dissection, or algebraic-degree growth of exact $k_{\mathrm{crit}}$).
   - Run full existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library modules) and `$HOME/.local/bin/aletheia audit-check --safety-scan` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Commit cleanly on `feat/multicell-prestress-stability`, push to `origin`, and open **ONE condensed PR** on `Foundation-0/verge`.

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B5_VERGE_STABILITY_DEC12.md` listing: PR URL + commit SHA, exact `F3` `-1784/15` + exact $k_{\mathrm{crit}}$ (including 2-cell vs 3-cell/4-cell scaling discovery!), `500`-lattice false-stable single-cell rate vs `0/500` compiler false-stable rate, median/p95 exact-$\mathbb{Q}$ latency, honest obstruction notes, and 3-mode + `audit-check` verdicts.
