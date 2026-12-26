ALETHEIA-SCOPE: systems

# Orthogonal Vector 4 Strike: Exact-Q Wilkinson-Tube Sign-Flip Cliffs in AC Power-Flow Jacobians, Orbital Conjunction Ellipsoids & SciPy/LAPACK (dsyevd / Cholesky)

You are executing a rigorous, strictly non-statistical, pure applied-mathematics and numerical-linear-algebra investigation under **Vector 4** (`Foundation-0/f0`): exact-rational (`fractions.Fraction` / `int`) vs IEEE-754 `float64` SciPy/LAPACK sign-flip cliffs near codimension-1 determinant and inertia boundaries (`det(J) = 0`, Sylvester inertia jump, SPD/Cholesky boundary).

## Strict Guardrails
- **Scope:** Classical numerical linear algebra, AC power-grid voltage-collapse Jacobians (IEEE 14/30/57-bus canonical topologies & Kuramoto swing-equation Hessians), orbital conjunction closest-approach covariance ellipsoids, and LAPACK/SciPy (`scipy.linalg.eigh` / `dsyevd`, `cholesky`, `lu` / `det`).
- **NO `lake build` or Lean compilation** (host `MemAvailable < 8 GiB`; bounded RAM, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` for NumPy/SciPy/SymPy and stdlib `python3 -I -B` where stdlib suffices.
- **Clone hygiene:** Clone `https://github.com/Foundation-0/f0.git` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/` to read the existing Vector 4 registration and repo conventions first, create a feature branch for a build-in-public PR to `Foundation-0/f0` (author & committer `Ahraz Arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` trailers), and `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/vector4_wilkinson/` cleanly before exit.
- **Discovery naming discipline (`LPI-108`):** Put all local research artifacts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/` and write your primary report to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/REPORT_VECTOR4_WILKINSON_CLIFFS.md`
  Do **NOT** create any `SOP27_WHY_PEEL_*.md` file and do **NOT** call `--mark-peeled` on `breakthrough_autopeel_check.py`.
- **Verification & public writing hygiene:**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) and apply it to all PR prose, READMEs, and issue/tracker comments (`0` internal IDs, `0` `/home/<user>` paths, `0` vendor names, `0` trailers).
  - Zero bare `assert` statements; verify every script under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error` using the interpreter required for SciPy/stdlib); emit `VECTOR4_WILKINSON_CERT.json` with SHA-256 and `SHA256SUMS`; run `$HOME/.local/bin/aletheia audit-check --safety-scan` on your local artifact directory AND staged PR folder; `PYTHONDONTWRITEBYTECODE=1`, `0` pycache.

## Scientific Mission (3 Independent Physical/Numerical Surfaces + Exact-Q Unification)
1. **Check Existing `Foundation-0/f0` Context First:**
   - Read the registered Vector 4 documentation and directory layout in `Foundation-0/f0` (plus any open PRs/branches on `Foundation-0/f0`) so this strike extends and fulfills Vector 4 cleanly without duplication.
2. **Surface 1 — AC Power-Flow Voltage-Collapse Jacobians & Kuramoto Swing-Equation Hessians (IEEE 14-bus & 30-bus canonical Y-bus / reduced Kron-Schur Jacobians):**
   - Construct canonical exact-rational (`fractions.Fraction`) AC power-flow Jacobians $J(\lambda)$ and symmetric Kuramoto swing-equation Hessians $H(\theta)$ (on standard IEEE 14-bus and 30-bus graph topologies and explicit radial/ring/mesh motifs) parameterized up to the saddle-node bifurcation (`det(J(lambda*)) = 0` / voltage collapse nose point).
   - Compare exact-$\mathbb{Q}$ Bareiss/Schur-complement inertia & sign of $\det(J)$ against IEEE-754 `float64` SciPy/LAPACK (`scipy.linalg.eigh(..., driver='evd')` / `dsyevd`, `scipy.linalg.cholesky`, `scipy.linalg.lu` / `det`).
   - Exhibit **certified exact-$\mathbb{Q}$ sign-flip cliff witnesses**: explicit rational operating points $(Y, \lambda, \theta)$ where exact $\mathbb{Q}$ certifies strict stability (`H > 0`, `det > 0`) or strict instability (`lambda_min < 0`, `det < 0`) while IEEE-754 `float64` `dsyevd`/`cholesky`/`det` returns the **OPPOSITE sign / false-positive SPD / false-negative stability verdict**! Measure exact Wilkinson-tube width $T_{\varepsilon_{\mathrm{mach}}}(\Sigma)$ vs condition number $\kappa_2(H)$ and Kron-Schur reduction conditioning!
3. **Surface 2 — Orbital Conjunction Closest-Approach Covariance Ellipsoids (3D Mahalanobis / Cholesky / Eigenvalue Sign-Flip Cliffs):**
   - Formulate the exact-$\mathbb{Q}$ combined positional covariance ellipsoid $C = C_1 + C_2 \in \mathbb{Q}^{3 \times 3}$ and B-plane / 3D closest-approach Miss-Distance-Squared quadratic form $d_M^2 = r^\top C^{-1} r$ for high-eccentricity / grazing-angle orbital conjunctions (anisotropic along-track vs radial covariance ratios $10^6$–$10^{15}$, realistic LEO/GEO conjunction regimes).
   - Prove the exact-$\mathbb{Q}$ Sylvester / Schur-complement / Faddeev–LeVerrier criterion for positive definiteness and collision-ellipsoid containment ($r^\top C^{-1} r \le R^2 \iff \det \begin{pmatrix} C & r \\ r^\top & R^2 \end{pmatrix} \ge 0$ when $C \succ 0$), and exhibit explicit exact-$\mathbb{Q}$ grazing conjunction configurations where IEEE-754 `float64` `cholesky`/`dsyevd`/`solve` produces a **sign flip** (false miss or false collision, or false non-SPD abort) even when the exact rational geometry is strictly safe/unsafe!
4. **Surface 3 — Exact-Q Unified Operator Theorem & Fast Exact/Interval Guard (Faddeev–LeVerrier + Gershgorin/Weyl + Regularized Shift $H_a = H + a I$):**
   - Prove and verify (exact $\mathbb{Q}$, zero floating-point proofs) the exact shared-operator characterization across BOTH surfaces:
     - Exact distance-to-singularity / inertia-flip radius in spectral and Frobenius norms (Eckart–Young / Weyl / Ostrowski–Sylvester congruence under Kron-Schur reduction);
     - Exact rational diagonal-shift / pre-conditioning bound ($H_a = H + a I$) and exact minimal integer-precision / Bareiss-Schur certification test that eliminates `float64` sign flips with explicit certified margin!
   - Include matched **honest `N0` controls** (well-conditioned regimes where `float64` `dsyevd`/`cholesky` agrees 100% with exact $\mathbb{Q}$, and clear prior-art distinction from classical Wilkinson/Higham backward error bounds — claim `N1` ONLY for genuinely new exact rational witnesses, tight Kron-Schur / conjunction discriminant formulas, or certified cliff-width comparisons).
5. **Ship Build-in-Public PR to `Foundation-0/f0` & Update Local Ledgers:**
   - Open a clean PR on `Foundation-0/f0` (adding the Vector 4 study folder, standalone exact verifier, `VECTOR4_WILKINSON_CERT.json`, `SHA256SUMS`, and `README.md` written with `apros` prose; post a concise update on `Foundation-0/f0`'s Breakthrough Tracker issue if one exists!).
   - Append concise entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

## Output Receipt
Write a concise receipt (<= 25 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs_receipt.txt`
containing:
- Exact verdicts (`N0`/`N1`) + crisp certified witness counts & formulas for Surface 1 (IEEE 14/30-bus / Kuramoto), Surface 2 (orbital conjunction ellipsoids), and Surface 3 (exact Schur/Wilkinson operator & shift bound)
- `PR_URL`, `COMMIT_SHA`, `TRACKER` (if posted)
- `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS`, `bare_asserts=0`, `path_leaks=0`, `lake_builds=0`, `NO_PEEL_MARKED=YES`, `CLEANUP_OK`.
