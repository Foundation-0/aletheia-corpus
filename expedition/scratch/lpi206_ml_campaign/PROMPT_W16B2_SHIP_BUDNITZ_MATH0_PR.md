# Task W16-B2: Ship Verified Budnitz `k=5` Boundary & Exact-Q Incidence/Deletion Study + Pure-Init Lean 4.36.0 Proof to `Foundation-0/math0` PR + SOP-27 Peel

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`.
Follow SOP-11b (Build-in-Public PR-First on our public org repo `Foundation-0/math0`), Law 3 (3x R4 parity, 0 bare asserts), Law 4 (honest scoping — explicitly credit Jacob Budnitz's `reduced-graphs-attaining-inertia-equality` and state clearly that his PDF reports a Lean proof for the `k>=6` classification while our study provides an independent exact-Q incidence/deletion certifier across `k=5..8`, explicit negative-curvature witnesses for non-matching deletions, and a Pure-`Init` Lean 4.36.0 proof of the algebraic Schur-complement matching sum-of-squares & `k=5` vs `k>=6` rank-one kernel-dimension split!).

## Inputs Already Verified On Disk
- `scratch/lpi206_ml_campaign/REPORT_W16B_BUDNITZ_COLLAB_BRIEF.md`
- `scratch/lpi206_ml_campaign/w16b_budnitz_collab/check_budnitz_general_k.py` (`3x R4` SHA `5f65e3e4a951...`)
- `scratch/lpi206_ml_campaign/w16b_budnitz_collab/k_normal.json`
- Reference Pure-`Init` Lean 4.36.0 package in `repos/math0/packages/unified-schur-cayley-lean/` (`lakefile.toml`, `lean-toolchain`, `UnifiedSchurCayley.lean`, `VerifyAxioms.lean`).

## Step 1: Write `SOP27_WHY_PEEL_W16B_BUDNITZ_COLLAB.md`
Create `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16B_BUDNITZ_COLLAB.md` with a clean `T1-T4` false-bedrock certificate ledger peeling:
1. `k=5` boundary (`a = (k-5)/(k-1) = 0`): why matching nullity jumps from `max(0, r-1)` (`k>=6`) to `r` (`k=5`), shifting equality cases within the matching family from `(full r=2, omit-one r=0,1)` to `(full r=1, omit-one r=0)`, while noting non-matching deletions & reducedness at `k=5` remain `OPEN_BOUNDARY`.
2. Indefinite Haynsworth Schur complement vs standard positive-Laplacian Kron/DtN (`PASS` vs `FAIL`).
3. Conway-99 numerical Order-10 residual vs strict rational primal feasibility (`FALSE_BEDROCK_SUSPECT` for conflating numerical residual with exact feasibility; companion bundle replay `OPEN_BOUNDARY`).
4. Claiming a "novel `k>=6` Lean formalization" without checking upstream (`FALSE_BEDROCK_SUSPECT` — Budnitz already reports a Lean proof for `k>=6` in his PDF).

## Step 2: Create Clean Worktree / Branch on `Foundation-0/math0` (Do NOT disturb dirty state if any)
1. Check `git -C repos/math0 status --short` and `git -C repos/math0 fetch origin main`.
2. Create an isolated git worktree under `scratch/lpi206_ml_campaign/w16b2_math0_wt` on new branch `feat/budnitz-inertia-k5-boundary` branched cleanly from `origin/main` (`d401aac0...` or latest `origin/main`).
3. Create directory `studies/budnitz-reduced-graph-inertia-boundary/` containing:
   - `README.md`: crisp, honest, scholarly writeup crediting Jacob Budnitz (`https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/`), stating exact theorem scope (`k=5..8` 28-case exact-Q certifier + analytical matching-family `k=5` vs `k>=6` nullity split + Pure-`Init` Lean 4.36.0 proof + exact negative controls + explicit `OPEN_BOUNDARY` for non-matching `k=5` classification), with ZERO internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `W16-*`), ZERO `/home/<user>` paths, ZERO secrets.
   - `certify_budnitz_inertia.py`: clean, stdlib-only (`fractions.Fraction`, `0` floats, `0` bare `assert`s) exact-Q certifier checking:
     - Exact incidence/deletion block adjacency construction `M = [[J-I, C], [C^T, J+I-C^T C - A(D)]]`,
     - Exact closed-form point-block inverse `(J-I)^{-1} = J/(k-1) - I` and Schur complement `S = I - A(D) + ((k-5)/(k-1)) J`,
     - Exact Bunch-Kaufman congruence (`1x1` and `2x2` hyperbolic pivots) verifying `P M P^T = L D L^T` and Haynsworth additivity `In(M) = In(J-I) + In(S)` across all 28 cases (`k=5,6,7,8`), reproducing all 5 published `k=6` inertias,
     - Exact negative controls: illegal non-matching path deletions emitting explicit rational negative-curvature witnesses `v^T S v < 0`, corrupted matrix rejections, and zero-pivot / `k=5` nullity shift checks!
   - `test_budnitz_inertia.py`: comprehensive stdlib unittest / runner (`0` bare `assert`s) passing `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical output JSON SHA-256!
   - `lean/`: self-contained Pure-`Init` Lean `4.36.0` package (mirroring `packages/unified-schur-cayley-lean/lean-toolchain` and `lakefile.toml` — ZERO Mathlib, builds in seconds!) proving with `0` `sorry`, `0` custom axioms (`VerifyAxioms.lean` + `$HOME/.local/bin/leanchecker --fresh RC=0`):
     - `point_block_inverse_identity`: for all `k != 1`, `(J_k - I_k) * (J_k/(k-1) - I_k) = I_k` (entrywise on diagonal & off-diagonal!),
     - `matching_quadratic_form_sum_of_squares`: for a matching edge `(x, y)` with `S_edge = [[1, -1], [-1, 1]]`, `x^2 - 2xy + y^2 = (x - y)^2 >= 0` and vanishes iff `x = y` (so `I - A(D)` is PSD with nullity exactly `r` when `D` has `r` disjoint edges and remaining vertices isolated!),
     - `rank_one_shift_k5_vs_k_ge_6`: for `a = (k-5)/(k-1)`, at `k = 5` `a = 0` so the rank-one term `a * (sum v_i)^2` vanishes identically (preserving all `r` matching-edge kernel directions `e_u + e_v`), whereas for `k >= 6`, `a > 0` so `v^T S v = 0` forces BOTH every matched pair `v_u = v_v` AND `sum v_i = 0` (cutting matching-subspace kernel dimension from `r` down to `max(0, r-1)` via explicit linear witness `(e_{u1}+e_{v1}) - (e_{u2}+e_{v2})` for `r >= 2` and strict positivity `(2)^2 * a > 0` for `r = 1`!).
     - `k5_vs_k6_inertia_equality_shift`: explicit exact integer/rational proof of `2p = q(q+1)` equality cases in the matching family (`q = k - 1`, `p_S = n_pairs - nullity(S)`, `p = 1 + p_S` -> `2p = q(q+1)` iff `n_pairs - nullity(S) = binom(k,2) - 1` -> at `k >= 6`: full `r=2` (`nullity=1`) or omit-one `r in {0,1}` (`nullity=0`); at `k = 5`: full `r=1` (`nullity=1`) or omit-one `r=0` (`nullity=0`)!).
   - Build Lean (`lake build` + `leanchecker --fresh` -> verify `RC=0` and `#print axioms` shows ONLY standard Lean axioms or none!).
   - Run full hygiene checks: `0` bare asserts via `ast.parse`, `0` `/home/` paths, `0` secrets, `0` internal IDs, `3x R4` byte-identical JSON SHA-256!

## Step 3: Commit, Push & Open PR on `Foundation-0/math0`
- Set `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
- Commit cleanly, push `feat/budnitz-inertia-k5-boundary` to `origin`, and open PR via `gh pr create --repo Foundation-0/math0 ...` with clean, direct scholarly PR description (0 internal IDs, 0 host paths, full verification commands & hashes).
- Remove temporary worktree cleanly after verifying PR URL!

## Deliverables
1. Live PR URL on `Foundation-0/math0`!
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16B_BUDNITZ_COLLAB.md`
3. `scratch/lpi206_ml_campaign/RECEIPT_W16B2_MATH0_BUDNITZ_PR.md` (strictly `<=20` lines: live PR URL, commit SHA, `3x R4` SHA-256, Lean theorem count, `lake build` + `leanchecker --fresh RC=0`, and hygiene PASS).
