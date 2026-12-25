# CrystalSpinor-0 Stage-2 Breakthrough Run — Exact SOP-27 Rescues on RTX 3080

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
Stage-1C proved our fused Triton kernels hit `211.2K tok/s` (`79.69x`, faster & `17.2%` greener than RoPE SDPA), `0` NaN/Inf, `0/301B` Linear & `0/258.2B` `Q4.11` Ewald OOR, and `E0..E5 6/6 PASS`, while `SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md` diagnosed every remaining `G1/G2/G3/G4/exit_control` failure down to exact T1/T2 equations.
Your mission: implement ALL 6 surgical Stage-2 rescues, verify CPU `3x -I` + GPU parity, and run the full converged 15-run Stage-2 RTX 3080 campaign (`$0` cloud spend) to settle once and for all whether `CrystalSpinor-0` beats RoPE on BOTH `1x`/`4x` bpb AND true T2 associative memory (`recall >> perm`) with `0` OOR across 100% of audited sites!

## 0. Mandatory First Reads
Read in full before coding:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/triton_crystalspinor_kernels.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v1c.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage1c_rtx3080.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1C_ROW_POW2.patch`

## 1. Environment & Non-Negotiable Rules
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (Triton 3.9.0, PyTorch 2.15.0+cu132, RTX 3080 8 GiB VRAM).
- **ALL GPU commands MUST be wrapped with:**
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1 CUDA_VISIBLE_DEVICES=0 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds <N> -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- **WEIGHTS=0 in `expedition/`**: NEVER leave `.pt`/`.pth`/`.safetensors`/`.bin` weight files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Use `/tmp/crystalspinor_stage2_tmp` if needed and delete before exiting.
- **0 bare `assert`s** (explicit `RuntimeError` guards for `-I -O -B` parity).
- **Strict GPU teardown**: `torch.cuda.memory_allocated() == 0`, `torch.cuda.memory_reserved() == 0`, NVML `<50 MiB` above baseline, real NVML power/energy logged (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
- **ZERO Lean builds**, **ZERO git pushes/PRs**, **ZERO cloud spend**.
- **DO NOT overwrite Stage-1C files** — create clean `crystalspinor_model_v2.py`, `test_stage2_cpu.py`, `run_stage2_rtx3080.py` (reusing `triton_crystalspinor_kernels.py` cleanly, extending it only if needed without breaking Stage-1C imports!).

## 2. All 6 Exact Stage-2 Rescues (from `SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1C.md`)
1. **Causal Local Conv (`k=4`) + Uncapped Ewald Gate (`G1` + `G4`):**
   - Add a lightweight causal depthwise `Conv1d(d_model, d_model, kernel_size=4, groups=d_model)` (left-padded by 3, `~3K` params) before the PCS/Ewald block in `L1/L2/L4/L5` (giving shift-binding `key_p -> val_{p+1}` in Layer 0 AND local byte n-gram capacity!). Keep `L3` RoPE fair/matched in total parameter count (give `L3` the same param budget / optional matched conv ablation OR verify param parity `<=5%` explicitly in the report!).
   - Raise/uncap `mix_gate` (allow full `[0, 1]` sigmoid initialized cleanly around `0.25-0.5`, removing the `<= 0.35` ceiling).
2. **Ewald Distractor-Preservation Init (`G4`):**
   - Change `ewald_beta.bias` initialization from `-1.0` ($\beta \approx 0.27 \implies (127/128)^{960} < 1/1800$ erasure!) to **`-4.0`** ($\beta \approx 0.018 \implies (2047/2048)^{960} > 62\%$ signal preservation across 960 distractors at init!).
3. **Eliminate `256x` T2/T3 Label Starvation (`G1` + `G4`):**
   - Run **`1,200` total updates per arm** (`BATCH=MICRO=32`, `T=256`, `4x` OOD `T=1024`) across all 15 runs (`L1..L5 x 3` seeds `{101, 202, 303}`):
     - `400` T1 byte-LM updates (`3.28M` bytes/arm, `2.67x` Stage-1C!),
     - `400` **multi-query T2 associative-recall updates** (pack **`8` independent key-value recall queries per sequence** at distinct positions instead of `1` scalar target/sequence, giving **`8 x (400/150) = 21.3x` more T2 supervision** while keeping the EXACT same `T2` held-out single-needle `T=1024` + permutation + decoy controls!),
     - `400` T3 hierarchical updates (also with denser valid supervision positions if applicable, keeping exact held-out T3 OOD evaluation vs `7/20 = 35%` chance!).
   - **CRITICAL FAIRNESS:** ALL 5 arms (`L1, L2, L3, L4, L5`) receive the **EXACT SAME** T1/T2/T3 training batches & step count per seed!
4. **Zero-OOR Bit-Format Theorem + `n=256` Eval Quantum (`G3`):**
   - Apply the verified direct-endpoint `pow2` scaling fix (`STAGE1C_ROW_POW2.patch`) on Linear & `ewald_pow2`.
   - Keep static `Q4.11` (`[-8, 8 - 2^{-11}]`) on Ewald (`0 / 258.2B` in Stage-1C).
   - Apply **Hopf-invariant symmetric radius $R = 1 - 2^{-14}$** (or signed `Q2.14` `[-2, 2 - 2^{-14}]`) on `sphere`, `pcs_initial`, and `pcs_store` writes so even `error_feedback` (`1 + 2^{-16}`) has strict headroom `> 0` -> target **`0` OOR across 100% of audited sites**!
   - Increase held-out evaluation sets from `n = 32` (`1/32 = 3.125%` quantum) to **`n = 256`** (`1/256 = 0.3906%` quantum!) for T2 recall, T2 perm/decoy, T3 OOD, quantization precision (`w8a8` & all `Q1.15` modes), and stability probes!
   - Keep live inner-recurrence `Q1.15` `R_stick` differential (`q115_nearest` vs `q115_truncate` vs `feedback`) on the converged Stage-2 weights!
5. **Decoupled Per-Task `L4` Matched-Lyapunov Calibration (`G2`):**
   - Fix `crystalspinor_model_v1c.py:293-301` in `v2`: DO NOT multiply `||field||` by `state_gain` inside `y = dt * alpha * ||field||` (eliminates the `4.265x` `r -> r^4` self-damping bug!). Restore `alpha_scale`, and fit a decoupled per-task `(alpha_scale, dt)` coarse-to-fine bracket on `T1`, `T2`, `T3` separately targeting `|lambda_L(L4) - lambda_L(L1)| <= 0.05` on held-out contracting pairs!
   - Also log the exact `SpinorWY` meridian-vs-azimuthal tangent energy split (`||v_mer||^2` vs `||v_az||^2`) on trained `L1` vs `L4`!
6. **Genuine Non-Isometric `exit_control` (`L5`):**
   - Replace `L5`'s isometric `SO(3)^M` `BlockExit` inside the loop with a genuinely **non-isometric** unconstrained linear mixing/projection (`det != 1`, `cond > 1`, matched parameter count!) inside the loop so `exit_control` cleanly tests chart distortion vs Hopf/Cayley isometry!

## 3. Execution & Honest Reporting
1. **Phase A (CPU `3x -I` + GPU quick parity):**
   - Run `test_stage2_cpu.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES=""`) verifying zero bare `assert`s, `Q2.14` / $R=1-2^{-14}$ zero-OOR margin, `beta.bias = -4.0` `(2047/2048)^960 > 0.62`, decoupled `L4` calibration math, non-isometric `L5` condition number `> 1`, and param parity.
   - Run a short guarded GPU sanity test (10 steps + parity check + microbenchmark) verifying `L1` speed stays high (`>=150K tok/s`), `0` NaN/Inf, `0` OOR, and peak VRAM `<= 2.5 GiB`.
2. **Phase B (Full 15-Run RTX 3080 Stage-2 Campaign):**
   - Run `run_stage2_rtx3080.py` inside a single guarded GPU invocation (`--timeout-seconds 1350`, per-arm wall cap `75s` so all 15 runs finish cleanly in `<=1,100s`!).
   - Report ALL numbers with 100% epistemic honesty (ZERO cherry-picking!):
     - `G1`: `T=256` bpb, `T=1024` bpb, `Δ1024` (`1x -> 4x` drift) for ALL `L1..L5 x 3` seeds!
     - `G2`: `lambda_L` per task (`T1/T2/T3`), `L4` held-out matched-`lambda_L` hit rate (`X/Y` at `<=0.05` & `<=0.02`), kick recovery %, and `||v_mer||^2` vs `||v_az||^2` split!
     - `G3`: Exact OOR counts at EVERY single site (`linear`, `ewald_q411`, `ewald_pow2`, `sphere`, `pcs_initial`, `pcs_store`), `n=256` precision/stability deltas across `w8a8`, `q115_nearest`, `q115_truncate`, `feedback`, AND live `R_stick` stuck rates!
     - `G4`: `n=256` `T=1024` T2 `recall_1`, `permutation`, `decoy_1`, **`recall_1 - permutation` (true prefix memory!)**, and T3 OOD accuracy vs `35.0%` chance!
     - `G5`: `tok/s`, updates completed, peak VRAM (`MiB`), real NVML power/energy (`W`, `mJ/tok`, `tok/J`, `Wh`), `0` NaN/Inf, `0 B` PyTorch / `<50 MiB` NVML teardown!
     - `Track E`: `E0..E5` pass/fail!
     - `exit_control`: non-isometric `L5` vs isometric `L1` (including condition number of `L5`'s in-loop linear map)!
3. Save outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`:
   - `crystalspinor_model_v2.py`, `test_stage2_cpu.py`, `run_stage2_rtx3080.py`
   - `STAGE2_VERDICT.json`, `CRYSTALSPINOR_V0_STAGE2_REPORT.md`
   - Updated `SHA256SUMS` (`sha256sum -c SHA256SUMS` verified!)
4. Write a concise `<=35L` coordinator receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE2_RECEIPT.md`
   summarizing overall verdict (`PROMOTE` / `PARTIAL` / `FALSIFIED`), per-gate pass/fail (`G1..G5`, `exit_control`, `E0..E5`), full `L1..L5` 3-seed means (steps, `tok/s`, `256` bpb, `Δ1024`, `T2 recall` vs `perm`, `T3 OOD`, `lambda_L`, `OOR` total, `NaN`), `L4` matched pairs, live `R_stick` delta, NVML energy & teardown proof.
