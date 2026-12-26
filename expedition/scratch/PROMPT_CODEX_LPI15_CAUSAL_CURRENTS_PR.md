You are formalizing and shipping a self-contained Pure-Init Lean 4 (v4.36.0, zero external dependencies, zero non-empty axioms) + exact-rational Python stdlib verification study on `Foundation-0/continuum` closing the exact 3-regime causal-currents continuum dichotomy.

## Working Directory & Source Inputs
- Worktree (already cloned & on branch `feat/causal-currents-continuum`): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_lpi15_causal_currents`
- Target study directory: `studies/causal-currents-continuum/`
- Primary Stage-1 reference files (READ ONLY — DO NOT copy internal IDs or host paths into the repo!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/verify_lpi15_causal_currents.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI15_CAUSAL_CURRENTS_CERT.json`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI15_CAUSAL_CURRENTS_DEC08.md`

## Core Deliverables inside `studies/causal-currents-continuum/`
1. **Pure-Init Lean 4 (`v4.36.0`) Package (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, zero external deps, zero `sorry`, zero warnings, `[]` axioms on EVERY theorem):**
   - `CausalCurrents.lean` (root import file)
   - `CausalCurrents/Arithmetic.lean`: exact cleared-denominator integer / rational $2\times 2$ matrix algebra (`Mat2`, `mul`, `sub`, `transpose`, `det`, `tr`, `comm`, `frobSq`, `scalar`, `diag`, `isOrthogonalScaled`) + exact `Rat` helpers.
   - `CausalCurrents/Regime1CommutingAttractor.lean`:
     - Universal commutator annihilation on isotropic scalars: `∀ c Q, comm Q (scalar c) = 0` and `frobSq (comm Q (scalar c)) = 0`.
     - Universal exact $2\times 2$ diagonal Wishart-Cayley pulse operator (matching the exact rational update from `verify_lpi15_causal_currents.py`): prove exact isotropic fixed point $S^* = (1-a) I_2$, exact positivity preservation, strict universal contraction of diagonal anisotropy $|T_a(u) - T_a(v)| < |u - v|$ for $0 < a < 1$ and $u, v > 0, u \ne v$ (and strict contraction of $\|[Q, S_t]\|_F^2$ for non-diagonal orthogonal $Q$), plus exact rational 5-pulse witness matching `313632/25` down to `7585651084492800000000 / 2008394004806202552975962273881` (`>= 3321516486847×` decay) and exact `0` commutator at $S^*$.
   - `CausalCurrents/Regime2DrivenNess.lean`:
     - Universal 3-ring Markov Kirchhoff-Kolmogorov theorem: for arbitrary positive transition rates $(w_{12}, w_{23}, w_{31}, w_{21}, w_{32}, w_{13})$, define the 3 spanning-tree weights $T_1, T_2, T_3$ and partition sum $Z = T_1 + T_2 + T_3 > 0$, prove exact edge-current conservation $J_{12} = J_{23} = J_{31} = J_{\mathrm{loop}} = (w_{12}w_{23}w_{31} - w_{21}w_{32}w_{13}) / Z$ (divergence-free $\nabla \cdot J = 0$), and prove the exact biconditional `J_loop = 0 ↔ w12 * w23 * w31 = w21 * w32 * w13` (Kolmogorov cycle condition $\Gamma = 1$).
     - Universal log-free algebraic entropy-production / TUR lower bound: $(w_+ - w_-)^2 \ge 0$ with strict positivity iff $w_+ \ne w_-$, vanishing iff detailed balance holds.
     - Universal Kirchhoff / Thomson-Schur current conservation law: for any symmetric $3\times 3$ conductance Laplacian with positive interior diagonal $L_{II} > 0$, prove exact Schur complement $\Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}$ is symmetric with zero row/column sums (`1^T * Lambda_2 = 0`), so boundary currents $I_B = \Lambda_2 V_B$ conserve total charge `1^T I_B = 0` for EVERY boundary potential $V_B$, and prove exact Dirichlet energy identity $V_B^\top \Lambda_2 V_B = \Lambda_{11}(V_1 - V_2)^2 \ge 0$.
     - Universal driven NESS vs isotropic null time-reversal dichotomy: prove that composing an orthogonal rotation $Q$ with an anisotropic diagonal drive $D$ breaks time-reversal symmetry ($\Phi_{\mathrm{fwd}} \ne \Phi_{\mathrm{rev}}$) whenever $D$ is non-scalar and $Q$ mixes axes, whereas for isotropic $D = c I$ the operators commute and $\Delta_{\mathrm{TR}} = 0$.
     - Concrete exact-rational witnesses: driven 3-ring $\Gamma = 12 \implies \pi = (7/26, 5/13, 9/26), J_{\mathrm{loop}} = 11/26 > 0$; detailed-balance 3-ring $\Gamma = 1 \implies \pi = (3/11, 2/11, 6/11), J_{\mathrm{loop}} = 0$; exact Schur conductance $\Lambda_2 = 41/26$; exact reversible vs non-reversible rejection discrepancy `-855/2048` vs `0`.
   - `CausalCurrents/Regime3CausalHorizon.lean`:
     - Universal rank-deficient idempotent projection non-injectivity: any linear map $P$ with $P^2 = P$ and a nonzero kernel vector $v \ne 0, Pv = 0$ fails injectivity everywhere (`∀ x, P (x + v) = P x ∧ x + v ≠ x`) and admits NO left inverse.
     - Universal $2\times 2$ determinant-zero non-injectivity (`det M = 0 → ¬ Function.Injective (mulVec M)`).
     - Universal asymmetric negative-cone clamping horizon: clamping negative coordinates destroys injectivity on every negative fiber.
     - Universal multiplicative zero-gate horizon: gating by $g = 0$ collapses every pair of distinct fast proposals to `0`, admitting no recovery map.
     - Concrete exact witnesses matching `verify_lpi15_causal_currents.py` (projective $\Pi_{W^\perp}$ with $\det = 0$ collapsing $(1,0)$ and $(16/25, -12/25)$ to $(16/25, -12/25)$; asymmetric barrier collapsing $(0, 0, -1/2, -1/2)$ and $(-1/4, -1/4, -3/4, -3/4)$ to $(0, 0, -1/4, -1/4)$; zero-gate collapsing distinct fast vectors to $(0, 0)$).
   - `CausalCurrents/VerifyAxioms.lean`: `#print axioms` for EVERY public theorem across all modules.
2. **Independent Pure-Stdlib Exact-$\mathbb{Z}/\mathbb{Q}$ Python Verifier (`verify_causal_currents.py` + `CAUSAL_CURRENTS_CERT.json`):**
   - ZERO `numpy`, ZERO floats, ZERO bare `assert` statements (use explicit helper raising `ValueError`).
   - Exact `fractions.Fraction` verification of all 3 regimes, exact 5-pulse rational decay witness, exact 2D driven-NESS vs isotropic-null time-reversal gap over $\mathbb{Q}$, exact 3-ring NESS vs DB ($\Gamma = 12$ vs $\Gamma = 1$), exact Kirchhoff/Thomson-Schur $\Lambda_2 = 41/26$ + Dirichlet energy conservation, exact projective/barrier/zero-gate irreversible collisions, plus `>= 8` adversarial mutant/perturbation kill checks (perturbing rates off detailed balance, perturbing scalar attractor, perturbing Schur interior elimination, full-rank invertible projection vs rank-deficient projection, nonzero gate vs zero gate).
   - Run full `3x -I` parity:
     - `python3 -I -B verify_causal_currents.py`
     - `python3 -I -O -B verify_causal_currents.py`
     - `python3 -I -B -W error verify_causal_currents.py`
   - Ensure deterministic JSON output (sorted keys, no timestamps or host paths).
3. **`README.md` (clean direct prose, zero hype, zero internal tracking IDs, zero host paths, zero AI/vendor/model mentions) & `SHA256SUMS`:**
   - Document the 3-regime mathematical structure, theorem index, build/verification commands (`lake build`, `leanchecker --fresh`, `3x -I` Python verifier), and honest scope boundary (pure mathematical continuum/Markov/network theorems; no unverified biological connectome claims).
   - Generate `SHA256SUMS` covering all tracked source/cert/doc files in `studies/causal-currents-continuum/` and verify `sha256sum -c SHA256SUMS`.

## Mandatory Verification & Shipping Steps
1. Acquire lock around EVERY Lean build & kernel check:
   - `flock /tmp/lean_build.lock bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_lpi15_causal_currents/studies/causal-currents-continuum && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_lpi15_causal_currents/studies/causal-currents-continuum && lake env "$HOME/.local/bin/leanchecker" --fresh CausalCurrents && lake env "$HOME/.local/bin/leanchecker" --fresh CausalCurrents.VerifyAxioms'`
   - Confirm ZERO warnings, ZERO `sorry`, ZERO non-empty axioms (`VerifyAxioms` output has ONLY `does not depend on any axioms`).
2. Clean any `.lake` build artifacts from git status (`git status` must NOT track `.lake/` or `__pycache__/` — add `.lake/` to study `.gitignore` if not already ignored by repo root).
3. Run Aletheia hygiene audit on `studies/causal-currents-continuum`:
   - `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_lpi15_causal_currents/studies/causal-currents-continuum --lean-audit --allow-project-import CausalCurrents --safety-scan`
4. Verify ZERO leaks in `git diff`: NO `/home/`, NO `LPI-`, NO `EXP-`, NO `Track S`, NO `SOP-`, NO `CS-`, NO `Co-Authored-By`, NO AI/model/CLI names.
5. Commit cleanly (author configured in repo, NO AI trailers), push branch `feat/causal-currents-continuum`, and open PR against `Foundation-0/continuum` using `gh pr create --body-file - <<'EOF'`.
6. Write a concise key-value receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi15_causal_currents_pr_receipt.txt` containing:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `THEOREM_COUNT=...`
   - `AXIOMS_NONEMPTY=0`
   - `LEANCHECKER_FRESH=RC0`
   - `PY_TOTAL_CHECKS=...`
   - `PY_FAILURES=0`
   - `CERT_SHA256=...`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
