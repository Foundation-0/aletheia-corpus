# Peer-Grade Lean 4.35.0 Contribution Staging for `emad-ii/physics`

## Context & Existing Warm Build
- Repo checkout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/repo` (`emad-ii/physics`, Lean `4.35.0`, zero `sorry`, `{propext, Classical.choice, Quot.sound}`).
- Your previous compiled `.olean` cache and already-proved Lean 4.35.0 snippets are preserved at:
  - Warm build directory: `/tmp/lpi486.NFs9Ca` (check `env` and `build.py`!)
  - Archived snippets: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/astra_lean_theorems/` (`sign`, `application`, `draft`, `core.lean`)
- Independent cross-family findings to formalize cleanly inside `emad-ii/physics` (zero `sorry`, zero new `axiom`, zero `native_decide`, zero warnings under `-DwarningAsError=true`):

## Exact Four Self-Contained Lean 4.35.0 Theorems to Prove & Verify
Choose the cleanest module placement matching `emad-ii/physics`'s existing conventions (do NOT break any existing theorems or `Checks.lean` / `Replay.lean`!):

1. **`ClockProjection` Signed-Branch Closure (`signed_clock` — already drafted in `astra_lean_theorems/sign`):**
   - Complete the classification for BOTH signs of the cubic term `B`:
     `(∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔ (c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L) ∨ (c = 0 ∧ a = 0 ∧ L = -2*H^2 ∧ B*b^2 = L)`
   - Explicitly show how the `B > 0` hypothesis in `classify` eliminates the sine branch (`B < 0`), plus the exact rational quadrature witness at `(X, Y) = (4/5, 3/5)`.

2. **`Limits.Spherical` Kottler Horizon Trichotomy:**
   - For the repo's already-defined `Limits.Spherical.f` (cubic `ρ³ - ρ + 2μ = 0` with `μ = |H| * M` and critical Nariai threshold `μ_* = 1 / (3 * √3)`, i.e. `27 * μ^2 = 1`), prove the exact algebraic/real-root trichotomy on `ρ > 0`:
     - `0 < 27 * μ^2 < 1`: strictly two distinct positive roots (black-hole + cosmological horizons),
     - `27 * μ^2 = 1` (`μ > 0`): unique positive double root at `ρ = 1 / √3` (extremal Nariai),
     - `27 * μ^2 > 1` (`μ > 0`): strictly zero positive roots (`f(ρ) < 0` on all `ρ > 0` — curvature singularity uncovered by any horizon within the static spherical ansatz).

3. **`Derivations.Alike` Exact Constant-Row-Sum Kernel Theorem + Anisotropic Counterexample:**
   - `Alike.lean` currently treats equicorrelated `G = (1-r)I + rJ` and notes Steps 4–6 do not see `G`.
   - Prove the sharp necessary-and-sufficient generalization: for a symmetric invertible matrix `G` with `1ᵀ G⁻¹ 1 ≠ 0`, the `G`-orthogonal reflection `T_G = I - (2 / (1ᵀ G⁻¹ 1)) (G⁻¹ 1) 1ᵀ` equals the Euclidean mirror `θ` IF AND ONLY IF `1` is an eigenvector of `G` (constant row sums `G 1 = λ 1`, which strictly includes non-equicorrelated cyclic graphs like `C_5`!).
   - Provide an explicit exact rational witness (e.g. `5×5` positive-definite Gram matrix from sign-symmetric weights on `{±1}^5` with non-constant row sums `[0,0,1,1,1]` or simplest explicit PD matrix) where `T_G ≠ θ`, demonstrating cleanly where equicorrelated invariance ends and why constant row sums are the exact structural hypothesis.

4. **`BeforeProjection` / `EightCurrent` `64 = 55 + 1 + 3 + 5` Ambient Rank & Radial-Complement Decomposition:**
   - In `BeforeProjection` / `EightCurrent`, the 9D `S³`-silent kernel `K(D)` (`3×3` matrix `D`) splits into:
     - 1D trace (`D = c I`): conservative radial gradient `(|z|² - 1) z` (whose Jacobian on `S³` is `2 z zᵀ`, complementary to the tangent sphere projector `I - z zᵀ`),
     - 3D skew-symmetric (`D = -Dᵀ`): nonzero off-`S³` non-conservative field (nonzero curl, no scalar potential),
     - **5D symmetric-traceless (`D = Dᵀ, tr D = 0`)**: **identically zero** on ALL of `ℂ × ℂ²` (globally silent off `S³` as well as on `S³`, pinning ambient rank at `59`, not `64`!).
   - Formalize the exact algebraic vanishing of the 5D symmetric-traceless kernel off `S³` + the nonzero off-`S³` response of the 1D trace & 3D skew parts (or whichever clean formulation aligns directly with `BeforeProjection.lean`'s exact definitions!).

## Hard Requirements
- Work inside a **fresh clean branch** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/emad_pr_worktree` (cloned from `repo`, NEVER dirtying `repo`!).
- Reuse the compiled `.olean`s from `/tmp/lpi486.NFs9Ca` or keep Lean single-threaded (`-j 1` / `LEAN_NUM_THREADS=2`, `-M 4096`) so RAM stays well under 4 GiB!
- Run Lean `4.35.0` verification with `-DwarningAsError=true` on ALL modified/added modules, verify `Checks.lean` / `Replay.lean` pass cleanly, and print `#print axioms` for every new theorem (MUST be subset of `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `axiom`, zero `native_decide`).
- Run `git diff` to produce `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_PR_PATCH.diff` and write a crisp verification report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_PR_STAGE_REPORT.md` (with exact theorem names, module paths, `#print axioms` receipts, build timings, and a ready-to-polish peer PR outline).
- Do NOT push or open any GitHub PR yourself — stop after staging and verifying `EMAD_PR_PATCH.diff` + `EMAD_PR_STAGE_REPORT.md`.
