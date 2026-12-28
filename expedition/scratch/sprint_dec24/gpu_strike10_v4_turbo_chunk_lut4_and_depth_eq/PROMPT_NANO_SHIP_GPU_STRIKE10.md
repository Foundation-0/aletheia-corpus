You are a careful release engineer shipping a verified, zero-defect GPU systems & quantization breakthrough package to `Moissanite-Labs/kernels` as a clean Draft PR (matching `#74` and `#75`).

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside long loops! Run synchronous bash commands cleanly and use bounded `gh pr checks` polling.
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/` directly (read-only source).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`GPU_STRIKE*`, `STRIKE*`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names in prose, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO weights, ZERO ELF binaries/shared objects, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, check BOTH `README.md` & `RESULTS.md` AND the PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings), AND verify live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE (READ-ONLY):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`
- Independent blinded 7-gate audit PASSED with ZERO defects (`VERDICT: PASS`, 0 R1, 0 R2, 0 R3; `76/76 SHA256SUMS` OK, `1.878 MiB`, `WEIGHTS = 0`, `512/512` zero-shared-code recomputed checks with `0` discrepancies, 3-mode byte-identical CPU replay, all `.cu` files compile cleanly for `sm_86` with `-Wall -Wextra -Werror -Wconversion`, `0` bare asserts, `0` shadowed loops, `apros 0/0`, uncontrolled-laptop GPU board-only NVML disclaimer present in `README.md`, `RESULTS.md`, and all 10 `.nvml.json` files).

TARGET REPO & PATH:
- Repo: `Moissanite-Labs/kernels`
- Fresh clone into `/tmp/ship_g10_kernels_pr` (DELETE `/tmp/ship_g10_kernels_pr` and `/tmp/pr_*g10_kernels*.md` after PR is created and CI+CodeQL pass!).
- Branch: `experiments/v4-turbo-chunk-lut4-and-depth-eq` (off `origin/main`).
- Destination directory inside repo: `experiments/v4_turbo_chunk_lut4_and_depth_eq/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. Clone `Moissanite-Labs/kernels` (`gh repo clone Moissanite-Labs/kernels /tmp/ship_g10_kernels_pr -- --depth 1`) and create branch `experiments/v4-turbo-chunk-lut4-and-depth-eq` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/.` into `/tmp/ship_g10_kernels_pr/experiments/v4_turbo_chunk_lut4_and_depth_eq/`.
4. Verify inside `/tmp/ship_g10_kernels_pr/experiments/v4_turbo_chunk_lut4_and_depth_eq/`:
   - `sha256sum -c --status SHA256SUMS` (`76/76` OK).
   - Confirm `0` `.lake/`, `0` `__pycache__`, `0` `*.pyc`, `0` model weights, `0` `/home/` paths, `0` internal IDs, `0` em dashes in `README.md`/`RESULTS.md`.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `RESULTS.md` (`0/0` on both).
   - Check `git status`: ensure ALL `77` files (`76` hashed + `SHA256SUMS`) are staged cleanly (`git add -f` if any file is ignored by root `.gitignore`, verify zero missing hashed files!).
5. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add v4-Turbo LUT4 decode, bit-exact chunked LUT4 prompt lookup and adaptive depth benchmarks"` (ZERO `Co-Authored-By`), and push branch `experiments/v4-turbo-chunk-lut4-and-depth-eq` to `origin`.
6. Write PR body to `/tmp/pr_body_g10_kernels.md` in Raz's voice with exact verified numbers from `RESULTS.md` (ZERO em dashes, ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names):
   - `v4-Turbo` four-bit decode (`half2` LUT + `uint4` loads + precomputed loop modulation on the exact same `v4` weights; `0/384` greedy flips, `0.0` max abs logit diff, `6/6` full-logit hashes identical): `36.885 tok/s` and `0.5401 tok/J` (`1.880x` speed and `2.026x` board efficiency over prior `v4`), winning all six axes (KL `0.05195`, Top-1 `87.99%`, raw PPL `21.016`, fitted PPL `20.270`, `tok/s`, `tok/J`) against custom `NF4` (`1.489x` speed / `1.536x` `tok/J`), `bitsandbytes 0.51.0` (`1.180x` speed / `1.167x` `tok/J`), and `bnb_cached` (`1.079x` speed / `1.054x` `tok/J`). Note honestly that the first 16-entry kernel reached `30.915 tok/s` before the final `half2`/`uint4` iteration on the same workloads.
   - Single-weight-read `chunk_lut4_gemv.cu` (`0 / 13,584,960` mismatches, `2.483x`/`2.855x`/`2.858x` at `W=4/6/8`) + `chunk_gemv_bf16.cu` (`0` mismatches, `2.22x-2.85x`) + zero-weight host prompt-lookup speculative decode: Suite A reaches `59.458 tok/s` and `0.7823 tok/J` (`1.644x` speed and `1.653x` efficiency over `v4-Turbo`, `3.073x` speed and `3.182x` efficiency over prior `v4`, `774/798` accepted, `7.85 us` mean lookup, zero draft weights/VRAM; `430.4 MB` snapshot+workspace for width-8 verify); Suite B stays at `0.9999x` speed and `1.0054x` efficiency with `0` speculative calls; `2,304/2,304` exact tokens and `18/18` identical final cache hashes.
   - Depth-essential causal pointer benchmark (`672,513` params/arm, 3 seeds `11, 22, 33`, `2,048` answers/seed): static two-graph batch-1 C++/CUDA adaptive `C` matches fixed 4-pass `B` at `100.0%` overall and `100.0%` hard accuracy (vs 2-pass `A` at `64.9%-66.9%` overall / `2.4%-4.2%` hard) while exiting early on `64.0%-65.5%` of examples for `1.292x-1.302x` speed and `1.288x-1.301x` efficiency over `B` with 100% repeat parity (honestly scoped to synthetic bounded pointer message passing, not natural language generalisation or equilibrium convergence).
   - Packaging & telemetry: `1.88 MiB`, `0` model weights, `76/76 SHA256SUMS`, 3-mode byte-identical CPU replay, `nvcc -Wall -Wextra -Werror -Wconversion` 0 warnings, peak board VRAM `4.66 GiB`, `0` live bytes / `2 MiB` post-exit on all 10 stages, and explicit uncontrolled-laptop GPU board-only 100 Hz NVML disclaimer (excluding CPU and RAM).
   Run `verify_apros_gate.py /tmp/pr_body_g10_kernels.md --dupes --strict` until `0` errors & `0` warnings!
7. Open a **DRAFT** PR (`--draft`) via `gh pr create --repo Moissanite-Labs/kernels --draft --base main --head experiments/v4-turbo-chunk-lut4-and-depth-eq --title "Add v4-Turbo LUT4 decode, bit-exact chunked LUT4 prompt lookup and adaptive depth benchmarks" --body-file /tmp/pr_body_g10_kernels.md`.
8. Read back live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/pr_live_g10_kernels.md`) and confirm `verify_apros_gate.py /tmp/pr_live_g10_kernels.md --dupes --strict` reports `0/0`!
9. Wait for ALL CI + CodeQL checks (`gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels --watch` or bounded check until complete). Confirm 100% PASS!
10. Clean up `/tmp/ship_g10_kernels_pr`, `/tmp/pr_body_g10_kernels.md`, `/tmp/pr_live_g10_kernels.md`, and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/NANO_SHIP_GPU_STRIKE10_RECEIPT.md` with PR URL, PR number, commit SHA, file count, `SHA256SUMS` status, live `apros` score, and exact CI+CodeQL status.
