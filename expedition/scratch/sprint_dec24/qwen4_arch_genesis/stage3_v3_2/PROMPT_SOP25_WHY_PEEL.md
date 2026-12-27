You are performing an honest, exact-number SOP-25 Expectation-Mismatch Inversion and SOP-27 Recursive "Why?" Peel on the completed RTX 3080 live GPU run of Stage-3 v3.2.

Working directory: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2

Inputs to inspect directly (primary T0 files only):
1. `gpu_run_r1/stage3_v3_2_gpu_results.json` (126 KB live RTX 3080 results; `overall_status = "FAIL"`, `post_exit_vram_mib = 2`).
2. The training/eval harness and kill-gate evaluator scripts in this directory (`*.py`).

Tasks:
1. Extract EVERY exact observed metric across Seed 370 and Seed 371 for all 4 arms (`fc_static_deep_v3_2`, `fc_v3_nope_warm`, `llama`, `qwen4_mini`):
   - Exact definition and numeric threshold of `KG-V3.2-1`, `KG-V3.2-2`, `KG-V3.2-3`, `KG-V3.2-4`.
   - Exact observed numbers vs thresholds (equal-work accuracy, equal-time accuracy, 1x/2x/4x/8x/16x OOD generalization, 4K decode latency/speedup, certified WD-CSD prune ratio & delta, VRAM, step timings, algorithmic FLOPs).
   - Explain exactly WHY `KG-V3.2-1` failed on both seeds, WHY `KG-V3.2-3` failed on both seeds, WHY `KG-V3.2-4` failed on Seed 370 but passed on Seed 371, and WHY `KG-V3.2-2` passed on both seeds.
2. Execute SOP-25 Expectation-Mismatch Inversion (isolate in 1 equation the hidden basis/symmetry/scaling/optimization assumption behind each failed gate) and SOP-27 Recursive "Why?" Peeling (peel layer by layer with T1-T4 false-bedrock sieve to mathematical/architectural bedrock; stop at proven bounds, zero speculation).
3. Distinguish prototype/harness friction (Law 2) from true structural architectural obstruction (Law 4). Propose the sharpest falsifiable next-step repair or kill decision (explicitly comparing against Arch-Genesis v4 CDQI if structurally relevant).
4. Write TWO files in this directory:
   - `SOP27_WHY_PEEL_STAGE3_V3_2.md` (full forensic tables, exact numbers, equations, Why-Peel layers, and concrete design/kill verdict).
   - `FINDINGS_STAGE3_V3_2_GPU.md` (strictly <= 30 lines, crisp coordinator-ready executive summary with exact numbers, root causes, and verdict).

Do NOT run GPU commands, do NOT modify `gpu_run_r1/`, and keep `PYTHONDONTWRITEBYTECODE=1`.
