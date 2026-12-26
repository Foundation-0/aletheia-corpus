# Finish CPU-Only Verification of `CrystalSpinor-0` Stage-1B Harness (`v1b`)

Context:
- In `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`, the previous worker already wrote:
  - `crystalspinor_model_v1b.py` (28,775 B)
  - `run_stage1b_rtx3080.py` (49,854 B)
  - `test_stage1b_cpu.py` (17,540 B)
- It hit timeout right before running the 3-mode isolated CPU verification and writing the receipt.

Hard Constraints:
- STRICTLY CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU executions, ZERO Lean builds.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (and `-I -O -B`, `-I -B -W error`) with `CUDA_VISIBLE_DEVICES=""`.
- Do NOT overwrite existing Stage-1 files (`CRYSTALSPINOR_V0_STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `run_stage1_rtx3080.py`, `crystalspinor_model.py`).

Steps:
1. Inspect `crystalspinor_model_v1b.py`, `run_stage1b_rtx3080.py`, and `test_stage1b_cpu.py` for completeness and ZERO bare `assert` statements.
2. Run `test_stage1b_cpu.py` in ALL THREE isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `CUDA_VISIBLE_DEVICES=""` and fix any bugs cleanly WITHOUT weakening any check:
   - `-expm1` + al-Kashi parity vs float64/exact reference
   - vectorized real-2x2 WY parity vs original `complex64` WY (`max_err < 1e-5`) and CPU speedup measurement
   - repaired Mod-5 uniform transition distribution (`p = 1/5`, zero `0`-absorption)
   - strict inner-recurrence `Q1.15` `round_half_even` vs `truncate` `R_stick` differential (`q = 4/5`, `[-2, 2]` vs `0`)
   - pow2-scaled linear `Q1.15` (`max_residual <= 0.5001 LSB`, zero overflow)
   - `--cpu-smoke` end-to-end mini-run across `L1..L5` verifying clean JSON/report output (remove any temp smoke output artifacts or keep under a clean `.cpu_smoke/` dir so real RTX 3080 outputs remain pristine).
3. Write concise receipt (`<=30L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_STAGE1B_PREP_RECEIPT.md` with exact `3x -I` check counts, vectorized WY parity max error & CPU speedup vs original eager `complex64`, exact param counts of `L1..L5`, and the exact RTX 3080 launch command wrapped in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.
