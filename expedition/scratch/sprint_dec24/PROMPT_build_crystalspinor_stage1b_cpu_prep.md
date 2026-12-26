# CPU-Only Prep: Implement & Unit-Test Repaired `CrystalSpinor-0` Stage-1B Harness (Round 4 `Track E` + `L1..L5` + `-expm1`/al-Kashi + Strict Inner `Q1.15`)

Hard Constraints:
- STRICTLY CPU-only (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU executions, ZERO Lean builds.
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/` (do NOT overwrite existing Stage-1 files `CRYSTALSPINOR_V0_STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, or `run_stage1_rtx3080.py`; create clean `crystalspinor_model_v1b.py`, `run_stage1b_rtx3080.py`, and `test_stage1b_cpu.py`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""`.
- ZERO bare `assert` statements (explicit `if not ...: raise ValueError(...)` so `-I -O -B` runs 100% of checks).

Inputs to read first:
1. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/FINDINGS.md`
3. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model.py` and `run_stage1_rtx3080.py`
4. `$HOME/Projects/expedition/scratch/sprint_dec24/opus13_spincontrol_wy/spincontrol_wy/propagator.py` (for the exact `-expm1(-y)` guard).

Deliverables:
1. `crystalspinor_model_v1b.py`:
   - Port `SpinControl-WY` radial `-expm1(-y)` + al-Kashi angular `sin^2(phi)/(1+cos(phi))` into `Re(beta) = -expm1(-y) + r * sin^2(phi)/(1+cos(phi))` (zero cancellation at small angle/step).
   - Replace slow eager `complex64` `solve_triangular` / Python inner chunk loops with a vectorized real-2x2 / `torch.compile`-friendly implementation (preserving exact mathematical equivalence verified against the original float64 reference to `<1e-5`!).
   - Support **strict `Q1.15` quantization INSIDE the spinor recurrence loop** (both `round_half_even` and `truncate` modes, so `R_stick` impact on actual recurrence/BPB is measured directly without FP32 masking!) AND **pow2-scaled linear `Q1.15`** (eliminating the `11-16%` unscaled-linear clipping artifact!).
   - Parameter-match all 5 Round 4 arms cleanly (`L1` CrystalSpinor-0, `L2` Local-LLG with matched FFN spins or explicit FFN-matched control, `L3` Looped-TF + RoPE, `L4` `gamma=0` with 21-point `dt` grid for exact Lyapunov matching `|\Delta\lambda| <= 0.02`, `L5` exit-inside-loop).
2. `run_stage1b_rtx3080.py`:
   - Implements the exact `870 s` (`<= 2.5 GiB` VRAM) Stage-1B RTX 3080 protocol from `SOP27_WHY_PEEL_CRYSTALSPINOR_V0.md`:
     - `60 s` compile/warmup,
     - `90 s` Round 4 `Track E` (`E0..E4` streaming exactness / `R_stick` / moving-field probes),
     - `540 s` `Track L` (`15` unified multitask checkpoints: `L1..L5 x 3` seeds `{101, 202, 303}`, `36 s/run`, cycling balanced `(T1, T2, T3)` microbatches with **repaired uniform Mod-5 `p=1/5`** — zero `0`-absorbing bias! — so `T2` recall & `T3` parity genuinely converge past chance),
     - `150 s` full eval (`1x->4x` T1 BPB, T2 single-needle recall + decoy, T3 `K=4,8,12`, inner-recurrence `Q1.15` nearest-even vs truncate `R_stick` differential, `w4a8`, `L4` 21-pt Lyapunov check, real NVML power/energy),
     - `30 s` teardown (`STAGE1B_VERDICT.json`, `CRYSTALSPINOR_V0_STAGE1B_REPORT.md`, `memory_allocated()==0`, `nvidia-smi < 50 MiB`).
   - Supports `--cpu-smoke` mode for fast CPU verification without GPU!
3. `test_stage1b_cpu.py`:
   - Verify in all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`):
     - Exact `-expm1` + al-Kashi parity vs float64/exact reference at `phi = 1e-8..pi`, `y = 1e-9..5.0`
     - Vectorized real-2x2 WY parity vs original `complex64` WY (`max_err < 1e-5`)
     - Fixed Mod-5 uniform class distribution check (chi-square / exact transition symmetry `p = 1/5`, zero `0`-absorption!)
     - Strict inner-recurrence `Q1.15` `round_half_even` vs `truncate` `R_stick` differential (`q=4/5`, `[-2, 2]` stuck vs `0` truncated)
     - Pow2-scaled linear `Q1.15` zero-saturation check (`max_residual <= 0.5001 LSB`, zero `2.3e5 LSB` overflow!)
     - Full `--cpu-smoke` mini-run across `L1..L5` verifying clean JSON/report output.
4. Write concise receipt (`<=30L`) to `$HOME/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_STAGE1B_PREP_RECEIPT.md` with exact `3x -I` check counts, CPU throughput speedup of vectorized real-2x2 WY vs eager complex64, exact param counts of `L1..L5`, and exact RTX 3080 launch command wrapped in `host_resource_guard.py`.
