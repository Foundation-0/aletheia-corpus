# Mission: Ship Live RTX 3080 Verified `Kalman_CSp1_Adjoint` (`SO(3)` + Möbius-Riccati Triton) to `Moissanite-Labs/kernels` + Post Honest RTX 3080 Paired Numbers on `Moissanite-Labs/kernels#84`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing any README, PR body, commit message, or GitHub comment!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR body, and GitHub comment MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO stock AI transitions, Raz's voice, British spelling where natural.
   - ZERO internal tracking IDs (`Door 26`, `Door 28`, `Door 30`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`, `CLOUD-*`).
   - ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names anywhere in committed files, diffs, PR body, or comments.
2. **NO GPU usage and NO Lean builds** (`CUDA_VISIBLE_DEVICES=""` everywhere).
3. **DO NOT use `/tmp` for git staging** (`/tmp` tmpfs quota can fill up). Stage temporary clones/worktrees inside `$HOME/.cache/pr_stage/kernels-kalman-csp1/` and delete `$HOME/.cache/pr_stage/kernels-kalman-csp1/` completely once pushed!

## Part A — Build-in-Public PR on `Moissanite-Labs/kernels` (Kalman `CSp(1)` + `SO(3)` Adjoint Triton)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton/`
1. Inspect `DOOR30_DOOR26B_KALMAN_SO3_TRITON_REPORT.md`, `gpu/STAGE1_VERDICT.json`, `SHA256SUMS`, `PREREG_DOOR30.md`, and the Python/Triton files (`triton_csp1_scan.py`, `triton_kalman_csp1_scan.py`, `door30_*.py`, `run_door30_gpu_bench.py`, `verify_door30_*.py`).
2. Clone `Moissanite-Labs/kernels` into `$HOME/.cache/pr_stage/kernels-kalman-csp1`, inspect existing layout and `PR #84`, and create branch `feat/kalman-csp1-so3-adjoint-triton` from `origin/main`.
3. Add a clean, self-contained study directory `studies/kalman-csp1-so3-adjoint/` containing:
   - Clean, renamed Python + Triton modules (remove `door30_` filename prefixes or internal `Door 26/30` references inside code/comments/README — verify imports and run CPU R4 3/3 verification!).
   - `README.md` (`apros 0/0`) reporting the live RTX 3080 Laptop GPU (8 GB) measured results from `gpu/STAGE1_VERDICT.json`:
     - All 5 preregistered gates PASSED (`wall_s = 83.04s`, `0 B` exit VRAM leak, `329.6 MiB` peak allocated, `969.2 MiB` peak sampled board memory, `53.57 W` avg NVML across `3,095` samples, `20,644.4 tok/J`, `1.171 Wh`).
     - `100%` elimination of positive length-extrapolation drift (`0.0000 bpb` vs `+0.9361 bpb` RoPE Transformer and `+0.1270 bpb` open-loop `CSp(1)`).
     - `-0.184` to `-0.206 bpb` better than matched Diagonal Linear SSM and `-0.260` to `-0.284 bpb` better than open-loop `CSp(1)` at `L=1024`.
     - `3.69x` higher `tok/s` and `4.48x` higher `tok/J` over matched RoPE Transformer at `L=2048`.
     - `+95.1` to `+96.4 pp` margin over both RoPE Transformer and Diagonal Linear SSM on non-Abelian `2T` group composition (`L=256, 1024`), exact FP64 Riccati residual `3.33e-16`, grad residual `2.05e-15`, `0.0` causal leak, `4/4` corruption rejections.
     - Tag `@orda-aska` cleanly for M1 Max Metal/MLX cross-architecture porting & comparison (exact unified-memory / Apple Silicon handoff section!).
   - Compact `receipts/rtx3080_stage1_summary.json` (stripped of giant raw traces if > 500 KB, or full `STAGE1_VERDICT.json` if `< 400 KB` — it is 361 KB, check for any `/home/` paths or internal IDs first and scrub if present!) and `SHA256SUMS`.
   - DO NOT commit parquet datasets (`data/*.parquet`) or `astra_ultra_door30.log` or `__pycache__/`.
4. Run CPU R4 3/3 verification (`CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error`) on the staged CPU/exact verifier inside `$HOME/.cache/pr_stage/kernels-kalman-csp1/studies/kalman-csp1-so3-adjoint/`. Check ZERO matches for `Door 26|Door 28|Door 30|door30|LPI-|SOP-|CS-|KG-|/home/`.
5. Run `verify_apros_gate.py --dupes --strict` on `README.md` and the PR body (`0/0` clean).
6. Push branch and open PR on `Moissanite-Labs/kernels` via `gh pr create`. Record the PR URL and commit SHA.

## Part B — Post Honest Live RTX 3080 Paired Numbers Comment on `Moissanite-Labs/kernels#84` (for `@orda-aska`)
Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/gpu/STAGE1_VERDICT.json`
1. Inspect `gpu/STAGE1_VERDICT.json` and `gh pr view 84 --repo Moissanite-Labs/kernels` to match the exact nomenclature in PR #84.
2. Draft a concise, completely honest, technically rich comment for `@orda-aska` reporting the live RTX 3080 Laptop GPU (8 GB) execution of the PR #84 stack:
   - **Honest verdict on `Z21 + LUT4` decode projection:** Failed its preregistered primary gate against `Zorn + LUT4` and dense quantized controls on RTX 3080 (`0.974x` at `m=1`, `0.852x` at `m=16`, `0.412x` at `m=256`, `0.285x` at `m=1024`), because `Z21` packing overhead exceeds its algebraic savings at decode and Tensor Core dense dominates compute-bound shapes.
   - **What genuinely won live on RTX 3080:**
     - **`Zorn 8D + LUT4` (`zorn_q`)**: **`2.140x` median paired speedup (`21/21` wins)** on `m=1, n=4096, k=4096` decode (`1.664x` cold pass; **`1.308x`, `21/21` wins** at `m=16`), alongside `2.072x` (`21/21` wins) for quantized vs raw FP16/BF16!
     - **Fused `CSp(1)` Triton scan vs doubling**: **`20.2x`** at `L=129` (`295.0 us` vs `5,949.2 us`), **`22.6x`** at `L=1024` (`329.7 us` vs `7,437.3 us`), and **`33.2x`** at `L=2048` (`325.6 us` vs `10,818.6 us`).
     - **`rank_bmm` structured training at `m=1024, n=4096, k=4096`**: **`1.153x`** faster than free dense (`3,955.6 us` vs `4,561.9 us`).
   - Point `@orda-aska` to our newly opened `Moissanite-Labs/kernels` PR for the Kalman `CSp(1)` + `SO(3)` adjoint Triton kernel (which passed all 5 live RTX 3080 gates, eliminated 100% of length-extrapolation drift, and hit `3.69x tok/s` & `4.48x tok/J` at `L=2048`), proposing the obvious next braid: **`Zorn 8D + LUT4` decode + Kalman `CSp(1)` `SO(3)` adjoint scan + `rank_bmm` training** on both RTX 3080 and M1 Max Metal/MLX!
3. Gate the comment with `verify_apros_gate.py --dupes --strict` (`0/0` clean, zero internal IDs, zero `/home/` paths, zero em dashes) and post via `gh pr comment 84 --repo Moissanite-Labs/kernels --body-file <file>`.
4. Delete `$HOME/.cache/pr_stage/kernels-kalman-csp1/` cleanly.

## Deliverable Receipt
Write receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton/KERNELS_DOOR30_PR_AND_84_COMMENT_RECEIPT.md`
Include: new PR URL, commit SHA, R4 3/3 output, `apros 0/0` confirmation, hygiene grep (`0` hits), `kernels#84` comment URL, and staging cleanup confirmation.
