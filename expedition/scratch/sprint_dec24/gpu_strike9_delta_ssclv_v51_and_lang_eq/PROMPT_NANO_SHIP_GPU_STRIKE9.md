You are a careful release engineer shipping a verified GPU systems & quantization benchmark package to `Moissanite-Labs/kernels` as a clean Draft PR (matching `#72`, `#73`, and `#74`).

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside long loops! Run synchronous bash commands cleanly and use bounded `gh pr checks` polling.
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- NEVER edit `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/` directly (read-only source).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- ZERO internal IDs (`GPU_STRIKE*`, `STRIKE*`, `Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), ZERO model/vendor/CLI/agent names in prose, ZERO `/home/` host paths, ZERO em dashes (`—`), ZERO weights, ZERO ELF binaries/shared objects, ZERO `__pycache__`/`*.pyc`.
- MUST follow `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, check BOTH `README.md` & `RESULTS.md` AND the PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0` errors, `0` warnings), AND verify live read-back via `gh pr view` AFTER creating the PR!

SOURCE DELIVERABLE (READ-ONLY):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`
- Independent blinded 7-gate audit PASSED (`VERDICT: PASS`, 0 R1 blockers, 0 R2 majors, 112/112 `SHA256SUMS`, `10.91 MiB`, `WEIGHTS = 0`, 3-mode byte-identical CPU replay `e7014a00...`, `.cu` compiles cleanly for `sm_86` with `-Wall -Wextra -Werror -Wconversion`, `apros 0/0` on BOTH docs, uncontrolled-laptop board-only NVML disclaimer present in `README.md`, `RESULTS.md`, and all 19 `.nvml.json` files).

TARGET REPO & PATH:
- Repo: `Moissanite-Labs/kernels`
- Fresh clone into `/tmp/ship_g9_kernels_pr` (DELETE `/tmp/ship_g9_kernels_pr` and `/tmp/pr_*g9_kernels*.md` after PR is created and CI+CodeQL pass!).
- Branch: `experiments/delta-ssclv-bf16-v51-and-lang-eq` (off `origin/main`).
- Destination directory inside repo: `experiments/delta_ssclv_bf16_v51_and_lang_eq/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. Clone `Moissanite-Labs/kernels` (`gh repo clone Moissanite-Labs/kernels /tmp/ship_g9_kernels_pr -- --depth 1`) and create branch `experiments/delta-ssclv-bf16-v51-and-lang-eq` from `origin/main`.
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/.` into `/tmp/ship_g9_kernels_pr/experiments/delta_ssclv_bf16_v51_and_lang_eq/`.
4. Verify inside `/tmp/ship_g9_kernels_pr/experiments/delta_ssclv_bf16_v51_and_lang_eq/`:
   - `sha256sum -c --status SHA256SUMS` (`112/112` OK).
   - Confirm `0` `.lake/`, `0` `__pycache__`, `0` `*.pyc`, `0` model weights, `0` `/home/` paths in `SHA256SUMS`, `README.md`, `RESULTS.md`, `0` internal IDs, `0` em dashes in `README.md`/`RESULTS.md`.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md` and `RESULTS.md` (`0/0` on both).
   - Check `git status`: ensure ALL `113` files (`112` hashed + `SHA256SUMS`) are staged cleanly (use `git add -f` if any `.json` or `.gz` is ignored by root `.gitignore`, verify zero missing hashed files!).
5. Commit cleanly with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add bit-exact chunked BF16 GEMV, delta speculative verification, 4-bit v5.1 negative result and adaptive LM benchmarks"` (ZERO `Co-Authored-By`), and push branch `experiments/delta-ssclv-bf16-v51-and-lang-eq` to `origin`.
6. Write PR body to `/tmp/pr_body_g9_kernels.md` in Raz's voice with exact honest PASS/FAIL numbers from `RESULTS.md` (ZERO em dashes, ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names):
   - Chunked BF16 projection kernel (`chunk_gemv_bf16.cu`, `sm_86`, `-Wall -Wextra -Werror -Wconversion` 0 warnings): PASS (`0 / 37,306,368` mismatches, `0` ULP matching exact per-shape cuBLAS reduction order across 77 projections / `138.4 MiB`, isolated speedups `2.395x` at `W=4`, `2.245x` at `W=6`, `2.892x` at `W=8`, cutting timing from `3.966 ms` to `1.369 ms`).
   - Exact per-loop independence (`0.0` max abs diff after zeroing `5,474,304` / `2,737,152` future elements) and bit-exact speculative delta verification: Parity PASS (`13,824/13,824` exact tokens and `108/108` exact final cache hashes across all 6 settings `24, 34, 26, 36, 28, 38`), honest Speed FAIL (`0.51608x` best paired ratio due to draft latency and `8.3%-18.1%` acceptance rate).
   - Four-bit activation-weighted `v5.1` evaluation: honest NO-GO (keep `v4`). Beat `v4` and `NF4` on KL (`0.048625` vs `0.051950`/`0.060461`) and Top-1 (`88.67%` vs `87.99%`/`85.60%`), missed raw PPL (`21.101` vs `v4` `21.016`), fitted PPL (`20.366` vs `20.270`), and speed gate (`99.49%` vs `99.5%`), while exposing that `NF4` led `v4` on speed (`24.72` vs `19.60 tok/s`) and energy (`0.3550` vs `0.2680 tok/J`) strictly from kernel overhead.
   - Causal 128-token WikiText-2 adaptive early-exit LM (3 seeds `11, 22, 33`): Static Two-Graph Batch-1 C++/CUDA dispatcher achieved `1.541x-1.550x` speed and `1.543x-1.545x` `tok/J` (`0` repeat flips) and beat fixed 4-pass `B` by `-12.6%..-14.8%` PPL, yet honest Gate 3 FAIL against dedicated 2-pass `A` (`71.75-72.15` vs `74.43-75.15`) because 4-pass `B` (`85.23-87.99`) did not beat 2-pass `A` on 1-epoch WikiText-2.
   - Packaging & telemetry: `10.91 MiB`, `0` model weights, `112/112 SHA256SUMS`, 3-mode byte-identical CPU replay, peak VRAM `4,291.2 MiB`, `2 MiB / 0%` teardown, and explicit uncontrolled-laptop GPU board-only 100 Hz NVML disclaimer (`476,869` readings across 19 `.nvml.json` files).
   Run `verify_apros_gate.py /tmp/pr_body_g9_kernels.md --dupes --strict` until `0` errors & `0` warnings!
7. Open a **DRAFT** PR (`--draft`) via `gh pr create --repo Moissanite-Labs/kernels --draft --base main --head experiments/delta-ssclv-bf16-v51-and-lang-eq --title "Add bit-exact chunked BF16 GEMV, delta speculative verification, 4-bit v5.1 negative result and adaptive LM benchmarks" --body-file /tmp/pr_body_g9_kernels.md`.
8. Read back live PR body (`gh pr view <PR_NUM> --repo Moissanite-Labs/kernels --json body -q .body > /tmp/pr_live_g9_kernels.md`) and confirm `verify_apros_gate.py /tmp/pr_live_g9_kernels.md --dupes --strict` reports `0/0`!
9. Wait for ALL CI + CodeQL checks (`gh pr checks <PR_NUM> --repo Moissanite-Labs/kernels --watch` or bounded check until complete). Confirm 100% PASS!
10. Clean up `/tmp/ship_g9_kernels_pr`, `/tmp/pr_body_g9_kernels.md`, `/tmp/pr_live_g9_kernels.md`, and write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/NANO_SHIP_GPU_STRIKE9_RECEIPT.md` with PR URL, PR number, commit SHA, file count, `SHA256SUMS` status, live `apros` score, and exact CI+CodeQL status.
