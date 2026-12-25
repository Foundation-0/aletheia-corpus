# Brief: Package Verified `Dory-2.0-4B` Stage 2 & 2B Engine Upgrades into Clean `Moissanite-Labs/quant` PR (CPU-Only, `LPI-353`)

STRICT `H4`: ZERO Claude anywhere. CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU usage — another worker owns the RTX 3080 slot!). ZERO `git push`. ZERO `gh pr create`. ZERO weights in git (`WEIGHTS=0`).

## Primary Verified Artifacts (`T^0` — DO NOT recompute GPU runs!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/DORY2_V7_STAGE2_RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/DORY2_V7_STAGE2B_RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7/` (`wy_gdp_lowering.py`, `STAGE2_VERDICT.json`, exact CPU verifier)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7_stage2b/` (`STAGE2B_VERDICT.json`, `verify_stage2b_exact.py`, `README.md`, batched parallel rollback & `A3` dynamic-row causal quant modules)

## Mission (Isolated Worktree of `Moissanite-Labs/quant` off `origin/main`!)
1. Locate `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (or clone shallow if needed; NEVER touch an active branch or open PR `#215` / `#217`!). Create an isolated worktree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/quant_dory_stage2b_wt` on new branch `feat/dory2-exact-parallel-rollback-and-wy` based on `origin/main`.
2. Inspect `Moissanite-Labs/quant` directory layout (`experiments/` or `dory2_stage2b/` — choose a clean non-conflicting path vs PR `#215` and `#217`!).
3. Add a clean, self-contained, reproducible package containing:
   - **Exact Householder-WY GDP lowering** (`S = A + K T (V^T - K^T A)`, verified `2.66e-15` FP64 / `2.38e-6` FP32 across 23 real Dory GDP layers, with honest note that eager PyTorch is slightly slower than fused sequential `0.1731 -> 0.1753 ms` at `M=1` so fused Triton lowering is the remaining step for runtime speedup),
   - **Exact Batched Parallel `M=K+1` Verification & Prefix Rollback Engine** (`0/288` greedy mismatches across all 6 arms — fixing Stage-1B's `41/192` bug — `0` byte GDP/conv/KV/logit prefix diffs across 12 audited prefixes, `3.974 GiB` peak VRAM, `56.26 vs 54.02 tok/s` on repetitive/code prompts, and honest reporting of `43.98 vs 54.24 tok/s` on diverse prompts at `2.00 vs 2.30` break-even),
   - **`A3` Dynamic-Row Causal Activation Quantization** (`0` changed prefix logits at `16 / 256 / 1024` across all tested arms),
   - **Honest Quantization & Loop-Conditioning Telemetry Note** (reporting `Q1..Q3` fresh BF16 RTN/AWQ `7.25–7.68` WT2-256 PPL vs NVIDIA's searched mixed NVFP4-adapted Stage-1B `6.7952`, the `1.432B` repeated-mixer vs `164.7M` conditioning breakdown, and the adaptive-loop early-exit negative result),
   - **Standalone CPU 3-Mode Verifier** (runs with ZERO scratch imports and ZERO GPU via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, passing `3x -I -B`, `-I -O -B`, `-I -B -W error` byte-identically!).
4. Hygiene audit across ALL added files: ZERO `/home/<user>` paths, ZERO secrets, ZERO weights/safetensors, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Track S*`), ZERO model/CLI/vendor names (except `NVIDIA` / `Dory 2.0` / `RTX 3080` factual target hardware & base model names — zero AI coding tool/assistant names!).
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`, draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/QUANT_DORY_STAGE2B_PR_BODY.md` ending with `> Automated posting by agentic team with human oversight.`, verify BOTH repo `README.md` and PR body with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`, 0 failures, 0 warnings!), and commit locally (NO `git push`!).
6. Write concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/QUANT_DORY_STAGE2B_PR_RECEIPT.md`.
