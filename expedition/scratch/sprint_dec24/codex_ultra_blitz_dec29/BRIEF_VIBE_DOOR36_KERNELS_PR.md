# Mission: Ship Native AVX-512 Exact Delayed-Reduction PQC & ZK-STARK Kernels (BabyBear 2.77x, KoalaBear 2.28x, Goldilocks 1.79x, Mersenne31 1.59x, Kyber 1.32x, Dilithium 1.16x) to `Moissanite-Labs/kernels`

Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door36_pqc_zk_avx512/`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing any README, commit message, or PR description!

## Hard Rules (Non-Negotiable)
1. **External Writing Gate (`apros` / SOP-24):** EVERY README, PR title, and PR body MUST pass:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` errors and `0` warnings.
   - ZERO em dashes (`—`), ZERO stock AI phrasing, Raz's voice, British spelling where natural.
   - ZERO internal tracking IDs (`Door 36`, `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-*`), ZERO `/home/<user>` paths, ZERO secrets, ZERO model/vendor/CLI/agent names in committed files, diffs, or PR body.
2. **NO GPU usage and NO Lean builds** (`CUDA_VISIBLE_DEVICES=""`).
3. **DO NOT use `/tmp` for git staging.** Stage in `$HOME/.cache/pr_stage/kernels-pqc-zk-avx512/` and delete cleanly after push!

## Execution Steps
1. Inspect `DOOR36_PQC_ZK_AVX512_REPORT.md`, C/C++ sources, headers, Makefile/build script, independent Python exact verifier (`verify_door36_exact.py`), benchmark receipts, and `SHA256SUMS`.
2. Clone `Moissanite-Labs/kernels` into `$HOME/.cache/pr_stage/kernels-pqc-zk-avx512` and create branch `feat/avx512-delayed-reduction-pqc-zk` from `origin/main`.
3. Stage `studies/avx512-delayed-reduction-pqc-zk/` containing:
   - Clean C11/AVX-512 kernel sources & benchmark harness (NO compiled binaries, NO `astra_ultra_door36.log`, NO `__pycache__/`).
   - Clean renamed exact Python verifier (`verify_exact.py`, zero bare `assert`s, zero internal IDs/host paths), benchmark receipts JSON/CSV, build script, and `SHA256SUMS`.
   - Clean `apros 0/0` `README.md` summarizing the measured native AVX-512 speedups (BabyBear quartic `2.766x` vs standard SIMD / `3.000x` vs Karatsuba, KoalaBear `2.284x` / `2.585x`, Goldilocks `1.786x` / `1.415x`, Mersenne31 `1.589x` / `1.685x`, Kyber NTT `1.318x`, Dilithium NTT `1.162x`), exact worst-case integer overflow proof bounds & bit margins, prior-art comparison (`Plonky3`, Harvey, Plantard, Seiler), and reproduction commands (include a brief NEON/AMX Apple Silicon note tagging `@orda-aska` if appropriate for portable SIMD cross-arch check!).
4. Inside `$HOME/.cache/pr_stage/kernels-pqc-zk-avx512/studies/avx512-delayed-reduction-pqc-zk/`:
   - Compile cleanly from source (`-O3 -march=native`) and run R4 3/3 verification (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming byte-identical exact bit-for-bit PASS across all fields and overflow proofs!
   - Remove any compiled temporary binary before `git add` so ONLY clean source + receipts + `SHA256SUMS` are committed!
   - Confirm `grep -rnE "Door 36|door36|LPI-|SOP-|CS-|KG-|CLOUD-|/home/" studies/avx512-delayed-reduction-pqc-zk/` returns `0` hits!
5. Gate `README.md` and PR body with `verify_apros_gate.py --dupes --strict` (`0/0` clean).
6. Commit, push, open PR on `Moissanite-Labs/kernels`, and delete `$HOME/.cache/pr_stage/kernels-pqc-zk-avx512/`.

## Deliverable Receipt
Write receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door36_pqc_zk_avx512/KERNELS_DOOR36_PR_RECEIPT.md`
Include PR URL, branch, commit SHA, R4 3/3 output, compile+test exit status, hygiene grep (`0` hits), `apros 0/0` confirmation, and cleanup confirmation.
