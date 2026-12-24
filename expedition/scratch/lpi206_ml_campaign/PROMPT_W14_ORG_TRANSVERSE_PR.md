# W14-ORG · Fold W11-A–W13-A Verified Operators into `Moissanite-Labs/transverse-interp` & Open Org PR (`codex/gpt-6.1-terra`)

## Mission (`SOP-11b` / `SOP-14` — Build-in-Public PR-First Org Capture)
We already staged a clean local worktree for `Moissanite-Labs/transverse-interp`:
- Worktree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/transverse_interp_pr_wt`
- Branch: `feat/swiglu-damper-and-fingerprint-tomography` (currently at `b082bbf333320247040df40dfce14e65b302c712` off `origin/main` `6460996fef30`, with `mechanistic_tomography/` + `tests/test_mechanistic_tomography.py`, `8/8` R4 tests passing).

Since `W10-D`, Peels 4, 5, and 6 (`W11-A`, `W12-A`, `W13-A`) ALL completed `3/3 R4` byte-identical verification (`RECEIPT_W11A.md`, `RECEIPT_W12A.md`, `RECEIPT_W13A.md`). Let's fold their **pure mathematical / algorithmic operators, unit tests, and exact empirical findings summary** cleanly into `mechanistic_tomography/` and **push + open the PR on `Moissanite-Labs/transverse-interp`**!

## Exact Scope
1. Inspect existing staged files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/transverse_interp_pr_wt` (`git status`, `git log -n 3`, `mechanistic_tomography/`, `tests/test_mechanistic_tomography.py`) and read ONLY the compact receipts (`RECEIPT_W11A.md`, `RECEIPT_W12A.md`, `RECEIPT_W13A.md`) and `T4` ledgers from `SOP27_WHY_PEEL_W11A_COMPOSITIONAL_BIRTH.md`, `SOP27_WHY_PEEL_W12A_NONLINEAR_SUM_AND_MEDIATION.md`, and `SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md`.
2. Add a clean, self-contained, zero-model-weight module `mechanistic_tomography/compositional_birth.py` (exported from `__init__.py`) implementing the exact verified bare operators from Peels 4–6 (NumPy/stdlib only, zero hardcoded model paths, zero bare `assert`s!):
   - `nested_operand_additive_projector(a_ids, b_ids)` & `nonlinear_unique_sum_fraction(H, a_ids, b_ids, k_ids)` — exact nested orthogonal projector $P_{\mathrm{joint}} - P_{\mathrm{add}}$ computing nonlinear `Unique sum U` (extra sum of squares beyond the full one-hot additive operand plane!).
   - `nested_prefix_echo_null(E_a, E_b, k_ids)` — static concatenated operand baseline `[W_embed[a], W_embed[b]]` averaged by `k` to guard against the nested-prefix echo mirage (`W11-A`).
   - `centroid_span_basis(residuals, labels)` & `ablate_and_rescue_subspace(H, Q_span, donor_vec)` — orthonormal centroid-span projection ablation & donor steering (`W12-A` / `W13-A` Rank-6 `h23` operator).
   - `matched_orthogonal_control(vec, rng)` — exact equal-norm orthogonal perturbation generator for `K`-seed matched controls.
3. Update `mechanistic_tomography/README.md` cleanly to document:
   - The complete verified tomography toolkit (SwiGLU negative-feedback damper, fingerprint tomography, compositional nonlinear-sum projector, nested-prefix echo null, subspace ablation/rescue).
   - Concise, honest scientific summary of the verified offline FP32 findings across the five checkpoints (including BOTH verified positive results AND every falsification / honest `OPEN_BOUNDARY`, e.g., tied embedding curve at `W_embed`, nested-prefix echo mirage, `MLP h23` single-layer nonlinear birth + `h23`→`h25` cross-code steering with `0` digit hijacks, Rank-6 ablation & disjoint rescue, and the prefix-`q` inversion where `B`/`I` `ADD` drops while `SUB` holds `32/32` and `Q` rises `20→27`!).
   - Clean scientific prose — **ZERO internal tracking IDs** (`Track S*`, `LPI-*`, `SOP-*`, `W11-A`, `W12-A`, `W13-A`, `CS-*`, `AUDIT-*`), **ZERO `/home/<user>` paths**, **ZERO secrets**, **WEIGHTS=0**.
4. Expand `tests/test_mechanistic_tomography.py` with comprehensive exact/synthetic unit tests for `compositional_birth.py` (testing projector idempotence $P^2=P$, exact zero `U=0` on any pure additive function $f(a)+g(b)$, exact `U=1` on pure nonlinear interaction, exact nested-prefix echo mirage reproduction on synthetic linear embeddings, exact Rank-$r$ ablation + donor rescue recovery, exact orthogonality & norm matching of `matched_orthogonal_control`, and `0` bare `assert`s — use explicit `if ...: raise AssertionError(...)` or `unittest.TestCase`!).
5. **Verify `3× R4` parity** inside `transverse_interp_pr_wt` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (or system `python3` with numpy):
   - `-I -B`, `-I -O -B`, `-I -B -W error` (remember `PYTHONPATH=.` when using `-I`!) — ALL tests PASS with `0` warnings and `0` bare `assert`s (verify via Python AST scan on all added `.py` files!).
   - Run leak hygiene check across `git diff origin/main`: confirm `0` `/home/` paths, `0` internal IDs (`LPI-`, `SOP-`, `Track S`, `W1[0-4]-`, `CS-`, `AUDIT-`), `0` secrets, `0` model weights/binary blobs.
6. **Commit, Push, & Open Org PR on `Moissanite-Labs/transverse-interp` (`SOP-11b` / `SOP-14`):**
   - Check `git fetch origin` and check existing open PRs (`gh pr list --repo Moissanite-Labs/transverse-interp --state open --limit 30`) so we don't duplicate an existing PR or conflict with `origin/main`!
   - Commit with explicit author & committer:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   - Push branch `feat/swiglu-damper-and-fingerprint-tomography` to `origin` (NO force-push!).
   - Open PR via `gh pr create --repo Moissanite-Labs/transverse-interp --base main --head feat/swiglu-damper-and-fingerprint-tomography ...` with a clear, honest scientific title and body (exact operators, verified results, explicit caveats/open boundaries, exact test commands).

## Deliverable
Write `scratch/lpi206_ml_campaign/RECEIPT_W14_ORG_TRANSVERSE_PR.md` (`<=20` lines): PR URL, branch, head commit SHA, file list, exact `3× R4` test counts, AST assert count (`0`), hygiene scan result (`0` leaks), and any open-PR overlap check note.
