# PR A Brief — Moissanite-Labs/kernels: Native C11/AVX2 Packed NVFP4/MXFP8 CPU Kernel + O(5) d=5 Crossover Study

**STRICT H4 / ZERO LOCAL GPU:** Zero Claude usage. Always run with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`. Do NOT touch local CUDA or `chabi/`. Do NOT push or run `gh pr create` — stop after a clean DCO-signed local commit (`git commit -s`) and write `PR_SUMMARY.md` (`<=25L`).

## Worktree & Sources
- Target git worktree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_kernels_inkling_w4` (branch `feat/inkling-cpu-packed-w4-and-o5-crossover`, based on `origin/main`).
- Verified Stage-1 sources in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml3_compiled_kernels/`:
  - `inkling_w4_kernel.c` (packed NVFP4 E2M1 + MXFP8 E4M3FN scalar + AVX2 + OpenMP kernels)
  - `o5_wy_kernel.c` (O(5) d=5 Block-UT Householder-WY vs dense 5x5 vs Givens+parity benchmark)
  - `run_strike_ml3.py`, `results_ml3.json`, `FINDINGS.md`

## Tasks
1. Inspect the top-level directory layout and existing CI workflows in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_kernels_inkling_w4` so the new study fits the repository's exact conventions (e.g. `studies/inkling-cpu-packed-w4/` or matching sibling studies).
2. Package cleanly inside the study directory:
   - `cpu/inkling_w4_kernel.c` (clean C11/AVX2/OpenMP source, zero host paths, zero internal IDs)
   - `cpu/o5_wy_crossover.c` (the d=5 dense/Givens vs Block-UT Householder-WY crossover benchmark)
   - `verify_kernels.py` — standalone, zero-bare-assert (`if not ...: raise RuntimeError(...)`) R4 verifier that compiles both C libraries on the fly with `gcc -O3 -march=native` (and scalar fallback check), verifies exact bit-for-bit decode & matvec agreement against pure-Python/NumPy references on synthetic deterministic tensors (no HF cache required so GitHub CI passes cleanly without downloaded weights!) AND optionally accepts `--hf-cache` to reproduce the real cached Inkling-2-Mini numbers (`3.327 ms` 8T NVFP4, `4.242 ms` 8T MXFP8, `15,925,248` codes, max error `3.81e-6`).
   - `README.md` + `PR_BODY.md` (keep `PR_BODY.md` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_A_KERNELS_BODY.md` outside the repo so `git status` stays clean).
3. **Mandatory `apros` prose gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, write `README.md` and `PR_A_KERNELS_BODY.md` in crisp, evidence-led British-English engineering prose (ZERO internal IDs like `LPI-*`, `KG-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `CS-*`, zero host paths `/home/<user>`, honest separation of synthetic CI checks vs local cached Inkling-2-Mini benchmarks, honest negative result on `O(5)` `d=5` WY being 2.1–2.8x slower than dense 5x5 and 9x slower than Givens). Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on both files until `0/0` violations.
4. **R4 3-mode verification:** Run `verify_kernels.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) inside the worktree with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and verify byte-identical JSON output and zero stderr/warnings. Also run any repo linters/tests defined in `.github/workflows/`.
5. **Clean DCO Commit:** Ensure no `.so`, `__pycache__`, `.pyc`, or binary artifacts are tracked (`git status`), check `0` host-path/secret leaks, commit with `git commit -s`, and write a `<=25L` summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/PR_A_KERNELS_RECEIPT.md` containing commit SHA, changed files, R4 hashes, and `verify_apros_gate.py` result.
