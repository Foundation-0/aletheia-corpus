# Vibe Task — Ship Door 28 Compute-Multiplier & Apple M1 Max Handoff PR to `Moissanite-Labs/kernels`

**Model:** `vibe mistral-5-0-flash`
**Target repo:** `Moissanite-Labs/kernels` (local checkout: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/kernels` or verify exact path first; use a clean temporary `git worktree` under `/tmp/kernels-door28-handoff` and REMOVE it cleanly afterward!)
**Target receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/KERNELS_DOOR28_M1MAX_PR_RECEIPT.md`

## Mission
Open a clean, build-in-public PR on `Moissanite-Labs/kernels` shipping our CPU-verified **Z21 Structured Block GEMM + LUT4 + CSp(1) Braided Stack & Apple Silicon Metal/MLX Handoff** so our peer swarm (`orda-aska` on MacBook Pro M1 Max) can immediately benchmark and ping-pong the Metal/MLX kernels while we run the CUDA/Triton RTX 3080 benchmark locally.

## Source Files to Inspect & Package
From `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door28_compute_multiplier_synthesis/`:
- Read `DOOR28_GRAND_COMPUTE_MULTIPLIER_BLUEPRINT.md`, `M1_MAX_HANDOFF_SPEC.md`, `PREREG_DOOR28.md`, `z21_octonion_linear.py`, `door26_scan_snapshot.py`, `triton_z21_block_gemm.py`, `braided_stack.py`, `door28_lm.py`, `run_door28_gpu_bench.py`, `run_door28_metal.py`, `verify.sh`, and check `verification/` + `SHA256SUMS`.
- Stage under a clean subdirectory in `Moissanite-Labs/kernels` (check existing layout of `Moissanite-Labs/kernels` first — e.g. `benchmarks/z21_csp1_braided/` or matching sibling studies!).
- **CRITICAL HYGIENE & EXTERNAL WRITING (`apros` MANDATORY):**
  1. First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`!
  2. ZERO internal IDs in ANY committed file, filename, README, or PR body (`Door 28`, `Door 25`, `Door 26`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-U*`, `EXP-Q*`). Rename files/references cleanly (e.g., `z21_lm.py`, `run_cuda_bench.py`, `run_metal_bench.py`, `M1_MAX_HANDOFF.md`, `PREREGISTRATION.md`, `README.md`), updating imports cleanly so every script runs cleanly!
  3. ZERO `/home/<user>` host paths, ZERO secrets, ZERO large binary weight files (`WEIGHTS=0`, do NOT commit `.tar.gz` archives or `__pycache__`).
  4. Re-run the CPU verification script (`CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...` and `-I -O -B` and `-I -B -W error`) INSIDE the worktree after any import/filename cleanup so we verify 100% of committed code runs with `rc=0`!
  5. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the new `README.md`, `M1_MAX_HANDOFF.md`, and PR body — MUST return `0` failures and `0` warnings!
  6. Push branch (`feat/z21-csp1-braided-metal-handoff`), open PR on `Moissanite-Labs/kernels` explicitly tagging `@orda-aska` in the PR body with concrete M1 Max Metal/MLX benchmark targets (`run_metal_bench.py`, exact parity tolerances, memory/bandwidth metrics to compare against our upcoming RTX 3080 run).
  7. Remove the temporary worktree (`git worktree remove --force /tmp/kernels-door28-handoff`) and verify `git worktree list` is clean.
  8. Write the compact receipt `KERNELS_DOOR28_M1MAX_PR_RECEIPT.md` with PR URL, commit SHA, file list, R4 3/3 CPU re-verification results, `apros` gate results, and clean worktree confirmation.
