# Task: Exact-Q IPM Barrier KKT vs Normal-Equations Condition Cliff, IEEE 118-Bus Voltage Collapse & Production SciPy/LAPACK Sign-Flip Caustics (`aska-physical/works`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator numerical linear algebra & power-systems strike for **`aska-physical/works`** (strictly disjoint from PRs `#44`, `#45`, and `#46`!).

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `TANGENTIAL-*`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/aska-physical/works.git` into `$HOME/.cache/aletheia-work/works-ipm-lapack-118bus`, check `gh pr view 44/45/46 --repo aska-physical/works --json files` to guarantee 100% file disjointness, branch `feat/ipm-kkt-lapack-118bus-cliffs` from `main`, push & open PR on `aska-physical/works`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Note: for exact-$\mathbb{Q}$ oracle script, use pure Python standard library (`fractions`, `math`) and verify under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. For production `SciPy`/`LAPACK` (`cholesky`/`eigh`/`ldl`) audit script, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — check `scipy`/`numpy` availability; if hosted GitHub Actions CI only has stdlib or numpy, keep the repo CI test purely stdlib OR gracefully skip/test according to repo CI workflow!). Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential_phys_wilkinson_receipt.txt` (to match `aska-physical/works` CI & repo conventions!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential02_ncs_jordan_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential03_photonic_passivity_ep_receipt.txt`

## Scientific Objectives (Exact-Q Theorems, Honest Tradeoffs & Production LAPACK/SciPy Verification)
Strip Interior-Point Method (IPM) KKT saddle-point / normal-equations conditioning, production `LAPACK`/`SciPy` (`dpotrf`/`dsyevd`/`ldl`) sign-flip caustics, and IEEE 118-bus AC power-flow voltage-collapse Jacobians to bare exact operators:

1. **Exact-$\mathbb{Q}$ IPM Normal-Equations vs Augmented-KKT Conditioning Wall ($\Theta(\mu^{-2})$ vs $\Theta(\mu^{-1})$):**
   - For a linear/quadratic program barrier step with primal-dual scaling $D(\mu) = \operatorname{diag}(d_1, \dots, d_m)$ ($d_j = \Theta(\mu)$ on active constraints, $d_j = \Theta(1/\mu)$ on inactive constraints) and full-rank $A \in \mathbb{Q}^{n \times m}$:
     - Prove exact-$\mathbb{Q}$ Haynsworth inertia identity linking the indefinite augmented KKT matrix $K(\mu) = \begin{pmatrix} -D(\mu)^{-1} & A^\top \\ A & 0 \end{pmatrix}$ to the positive-definite normal equations $S(\mu) = A D(\mu) A^\top$: $\operatorname{In}(K) = (n, m, 0)$ iff $S(\mu) \succ 0$!
     - Construct an explicit minimal exact-$\mathbb{Q}$ active/inactive face LP family ($n=2, m=4$ and $n=3, m=6$) with exact closed-form eigenvalues/determinants proving that forming normal equations squares the barrier scaling spread ($\kappa(S(\mu)) = \Theta(\mu^{-2})$) whereas scaled augmented KKT maintains $\kappa(K_{\mathrm{scaled}}(\mu)) = \Theta(\mu^{-1})$!
     - Prove exact finite-precision breakdown thresholds: `FP32` `dpotrf` / `dsyevd` on normal equations $S(\mu)$ suffers **spurious Cholesky failure / negative eigenvalues** at $\mu \sim 10^{-4}$ (and `FP64` at $\mu \sim 10^{-8}$), whereas regularized augmented KKT / pivoted `LDL^T` + iterative refinement preserves exact Haynsworth inertia orders of magnitude deeper!
     - **Honest Regularization Tradeoff (`E(C, B)`):** Certify exact primal-dual shift $\begin{pmatrix} -D^{-1} - \delta_p I & A^\top \\ A & \delta_d I \end{pmatrix}$: eliminates `100%` of factorization failures, **yet** prove the exact step-direction distortion bound showing when over-large $\delta_d$ destroys dual feasibility (explicit exact-$\mathbb{Q}$ witness!).

2. **Production `SciPy` / `LAPACK` (`dpotrf` vs `dsyevd` vs `ldl`) Sign-Flip Disagreement Audit:**
   - Across `>= 24` deterministic ill-conditioned SPD / KKT / Vandermonde / Lauchli-style families in `FP32` and `FP64` (using `scipy.linalg.cholesky`, `scipy.linalg.eigh(..., driver='evd')` [`dsyevd`], and `scipy.linalg.ldl` on CPU, `< 150 MiB` RAM):
     - Document exact verified instances where **exact-$\mathbb{Q}$ proves strict SPD ($M \succ 0$)**, yet `LAPACK` `dpotrf` and `dsyevd` **disagree with exact-$\mathbb{Q}$ AND even disagree with each other** on positivity/inertia (`dpotrf` passes while `dsyevd` reports negative min eigenvalue, or vice versa)!
     - Measure exact recovery rate of (a) diagonal shift $\delta I$, (b) `FP64` residual iterative refinement of `FP32` factor, and (c) pivoted `LDL^T` inertia guard!

3. **118-Bus Sparse Power-Grid Kron-Reduced Jacobian Voltage-Collapse Caustic:**
   - Construct a clean deterministic 118-bus synthetic/benchmark IEEE-topology sparse admittance/power-flow network (pure exact rational topology + realistic susceptance/loading ramp $\lambda \to \lambda_{\mathrm{crit}}$ approaching the saddle-node voltage-collapse caustic $\det J(\lambda_{\mathrm{crit}}) = 0$!):
     - Certify exact rational Kron reduction & exact Schur inertia transition across $\lambda_{\mathrm{crit}}$ (using sparse/block exact-$\mathbb{Q}$ or exact determinant-sign witness on reduced active boundary buses, keeping runtime `< 30s` and RAM `< 150 MiB`!).
     - Measure exact `FP16`/`FP32`/`FP64` `dpotrf`/`dsyevd` **false-stable** (missing voltage collapse when $\lambda > \lambda_{\mathrm{crit}}$!) and **false-collapse** (tripping prematurely when $\lambda < \lambda_{\mathrm{crit}}$!) margins near $\lambda_{\mathrm{crit}}$, comparing raw vs diagonally shifted vs scaled-KKT formulations across `>= 24` perturbed loading seeds + matched randomized-graph nulls!

4. **Mandatory Recursive "Why?" Peeling to Mathematical/Physical Bedrock:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* down to mathematical/numerical bedrock (condition-number squaring in Gram/normal-equation products $A D A^\top$, backward-stability vs forward-inertia gap of `LAPACK` Householder/Cholesky algorithms near $\det = 0$, and saddle-node Jacobian coalescence in AC power flow), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`aska-physical/works`)
1. Inspect `aska-physical/works` layout and CI workflow (verify whether CI installs `numpy`/`scipy` or only stdlib; ensure repo CI passes 100% cleanly!). Create a strictly disjoint subdirectory on branch `feat/ipm-kkt-lapack-118bus-cliffs`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), exact-$\mathbb{Q}$ verifier script + `SciPy`/`LAPACK` audit script, and compact deterministic JSON summary (`WEIGHTS=0`).
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `aska-physical/works` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/works-ipm-lapack-118bus` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential04_ipm_lapack_118bus_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`, `DISJOINT_FROM_PR44_45_46=YES`
- Exact IPM $\mu^{-2}$ vs $\mu^{-1}$ numbers, `dpotrf` vs `dsyevd` vs exact-$\mathbb{Q}$ disagreement counts, 118-bus false-stable/false-collapse counts, and regularization tradeoff witness
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
