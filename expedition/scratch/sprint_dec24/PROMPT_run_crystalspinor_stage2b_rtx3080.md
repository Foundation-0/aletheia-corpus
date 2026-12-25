# CrystalSpinor-0 Stage-2B — Surgical Rescue of Mystery A & Mystery B on RTX 3080

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
Stage-2 proved our Zero-OOR Bit-Format Theorem at `0 / 2,000,299,267,800` (2.00 TRILLION audited values!), `0` NaN/Inf, `E0..E5 6/6 PASS`, live `R_stick` `feedback` beating `nearest` on BOTH `Δ1024` (`-0.00190 bpb`) and recall (`+0.195 pp`), and the sole non-chaotic `L1 s202` beat RoPE at `1024` by **`-0.7357 bpb`** (`2.9166` vs `3.6523`) with `+0.00080 bpb` `Q1.15` error!
`SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2.md` proved exact root causes for Mystery A (step-0 `L1=3/2` conv + uncapped `mix_gate` origin pole) and Mystery B (`L4` eval overwrite + `beta=-4` `13.5x` grad kill + `5.2%` SNR Ewald chokepoint).
Your mission: implement ONLY the 4 surgical Stage-2B fixes (`crystalspinor_model_v2b.py`, `test_stage2b_cpu.py`, `run_stage2b_rtx3080.py`), verify step-0 `lambda_init < 0` + `3x -I` CPU + GPU parity, and run the full converged 15-run Stage-2B RTX 3080 campaign (`$0` cloud spend) under `< 1,000 s`!

## 0. Mandatory First Reads
Read in full before coding:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v2.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage2_rtx3080.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/triton_crystalspinor_kernels.py`

## 1. Environment & Non-Negotiable Rules
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (Triton 3.9.0, PyTorch 2.15.0+cu132, RTX 3080 8 GiB VRAM).
- **ALL GPU commands MUST be wrapped with:**
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1 CUDA_VISIBLE_DEVICES=0 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds <N> -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- **WEIGHTS=0 in `expedition/`**: NEVER leave `.pt`/`.pth`/`.safetensors`/`.bin` weight files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **0 bare `assert`s** (explicit `RuntimeError` guards for `-I -O -B` parity).
- **Strict GPU teardown**: `torch.cuda.memory_allocated() == 0`, `torch.cuda.memory_reserved() == 0`, NVML `<50 MiB` above baseline, real NVML power/energy logged.
- **DO NOT overwrite Stage-2 files** — create clean `crystalspinor_model_v2b.py`, `test_stage2b_cpu.py`, `run_stage2b_rtx3080.py`.
- **ZERO Lean builds**, **ZERO git pushes/PRs**, **ZERO cloud spend**.

## 2. The 4 Exact Surgical Stage-2B Fixes (from `SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE2.md`)
1. **Fix A1 — Kill Mystery A at Step 0 (`L1 lambda_init < 0`, Zero Origin Poles):**
   - Restore `mix_gate` cap strictly below `1/sqrt(3) = 0.5774`: `gate = 0.35 * torch.sigmoid(self.mix_gate)` (or `0.45`, strictly `< 0.5774` so `||pcs + g*delta||_2 >= 1 - g*sqrt(3) > 0.22` ALWAYS — zero `1/r` origin poles!).
   - Normalize `local` conv taps to unit-L1 init `[0.0, 0.0, 1.0/3.0, 2.0/3.0]` AND enforce per-channel L1-norm clamp `<= 1.0` in forward (`w = w / w.abs().sum(dim=-1, keepdim=True).clamp(min=1.0)`) so `local` conv can NEVER amplify loops (`<= 1.0^4 = 1.0`).
   - Bound chiral precession cleanly: `gamma = 2.0 * torch.tanh(self.gamma_proj(state) / 2.0)` (preventing unbounded `||v_az||` drift while preserving full chiral expressivity!).
   - **Pre-flight verify on CPU:** `L1` step-0 `lambda_init < -0.25` (contractive!) and `L4` step-0 `lambda_init < -0.50` across all 3 seeds BEFORE running GPU training!
2. **Fix B1 — Kill Mystery B Ewald Bottleneck (Full-SNR Direct Residual + Lag-1 Key Alignment):**
   - Replace the shared conv feed into `ewald_k/q/v` with **separate lightweight causal `k=2` depthwise convs**:
     - `ewald_k_conv`: initialized to **`[1.0, 0.0]`** (lag-1 shift! So at tick `p+1`, `key_p` aligns directly with `val_{p+1}`!) with unit-L1 clamp `<= 1.0`.
     - `ewald_qv_conv` (or direct `x` / `[0.0, 1.0]` lag-0 init!): so `val_{p+1}` writes at tick `p+1` and `query_q` reads at tick `q` with exact lag alignment!
   - Set `ewald_beta.bias` initialization to **`-2.0`** ($\beta_0 \approx 0.119$, `6.24x` healthier gate gradient than `-4.0` while still retaining memory much longer than `-1.0`!).
   - **Direct Ewald Residual Branch (CRITICAL!):** Route `ewald_read` (`ewald_delta_triton` output) **directly into the workspace / block output residual** (`h = h + ewald_res_proj(ewald_read)` with clean residual scaling & zero-OOR `Q4.11`/linear tracking) INSTEAD of choking it solely through `stereographic_to_s2 -> field_from_ewald` (which had `5.2%` SNR / `0.27%` field energy!). Keep the Ewald-to-field coupling optional/additive or replace the choked stereographic bottleneck cleanly while preserving all `E0..E5` invariants and exact `0` OOR across every store (`linear`, `Q4.11`, `sphere Q2.14`, `pcs_store R=1-2^-14`, `pcs_initial`, `ewald_pow2`)!
   - Verify param parity across `L1..L5` (`<= 5%` vs `L3` RoPE) explicitly!
3. **Fix B2 — Kill `L4` Eval Sabotage:**
   - Evaluate `L4` on `T1`, `T2`, `T3`, `G1`, `G3`, `G4` using its **RAW trained weights (`alpha_scale=1.0, dt=0.5`)** — NEVER overwrite `L4`'s trained parameters with calibration sweeps!
   - Run the post-hoc `G2` decoupled `(alpha_scale, dt)` matched-Lyapunov sweep on a **saved/restored parameter state** strictly for the `G2` matched-$\lambda$ test against `L1` (which is now contractive on all 3/3 seeds!).
4. **Fix G5 Wall Budget (`< 1,000 s` Total Wall Time):**
   - Keep `BATCH=MICRO=32`, `T=256`, `4x` OOD `T=1024`, `1,200` updates/arm (`400` T1 + `400` 8-query T2 + `400` T3 — IDENTICAL batches across ALL 5 arms `L1..L5` per seed!), `n = 256` held-out eval sets.
   - Drop redundant `row_pow2` auditing on non-`L1` arms (keep full `row_pow2` audit on `L1`, and keep `linear`, `Q4.11`, `sphere Q2.14`, `pcs_store R=1-2^-14`, `pcs_initial`, `w8a8` on ALL arms) and trim unnecessary Python eval overhead so total end-to-end campaign runtime stays cleanly **`< 1,000 s`** (`G5 PASS`)!

## 3. Execution & Honest Reporting
1. **Phase A (CPU `3x -I` + Quick GPU Micro-Check):**
   - `test_stage2b_cpu.py`: run `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES=""`) verifying zero bare `assert`s, step-0 `L1 lambda_init < -0.25`, `ewald_k_conv` exact lag-1 shift alignment (`k[p+1] == x[p]`), direct Ewald residual gradient norm ratio (`>= 10x` stronger than Stage-2's `5.2%` SNR chokepoint!), `Q2.14`/`R=1-2^-14`/`Q4.11` zero-OOR margins, and param parity.
   - Quick guarded GPU sanity check (20 steps of `L1` on T2 synthetic recall!): confirm `L1` T2 loss actually drops cleanly below `ln(16) = 2.773` AND `max_grad_norm < 50` (ZERO `10^6` explosions!) BEFORE running the full 15-run campaign!
2. **Phase B (Full 15-Run RTX 3080 Stage-2B Campaign):**
   - Run `run_stage2b_rtx3080.py` via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds 1350`.
   - Report EVERY metric with 100% epistemic honesty:
     - `G1`: `T=256` bpb, `T=1024` bpb, `Δ1024`, and `L1 - L3` at both lengths across all 3 seeds!
     - `G2`: `lambda_L` per task, `L4` raw eval vs `L4` post-hoc matched-$\lambda$ hit rate (`X/9` at `<=0.05` & `<=0.02`), kick recovery %!
     - `G3`: Exact OOR total across all audited values (`target: 0`), `n=256` `w8a8` & `Q1.15` (`nearest`/`truncate`/`feedback`/`row_pow2`) bpb & recall deltas, and live `R_stick` stuck rates!
     - `G4`: `n=256` `T=1024` T2 `recall_1`, `permutation`, `decoy_1`, **`recall_1 - permutation` (real prefix memory!)**, plus `recall_4`/`recall_8`, AND T3 OOD accuracy vs `35.0%` chance!
     - `G5`: `tok/s`, total wall time (`< 1,000 s` target), peak VRAM (`MiB`), real NVML power/energy (`W`, `mJ/tok`, `tok/J`, `Wh`), `0` NaN/Inf, `0 B` PyTorch / `<50 MiB` NVML teardown!
     - `Track E`: `E0..E5` pass/fail!
     - `exit_control`: non-isometric `L5` (`cond > 1`, non-exploding!) vs isometric `L1`!
3. Save outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`:
   - `crystalspinor_model_v2b.py`, `test_stage2b_cpu.py`, `run_stage2b_rtx3080.py`
   - `STAGE2B_VERDICT.json`, `CRYSTALSPINOR_V0_STAGE2B_REPORT.md`
   - Updated `SHA256SUMS` (`sha256sum -c SHA256SUMS` verified!)
4. Write a concise `<=35L` coordinator receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE2B_RECEIPT.md`
   summarizing overall verdict (`PROMOTE` / `PARTIAL` / `FALSIFIED`), per-gate pass/fail (`G1..G5`, `exit_control`, `E0..E5`), full `L1..L5` 3-seed means (steps, `tok/s`, `256` bpb, `1024` bpb, `Δ1024`, `T2 recall` vs `perm` & `Gap pp`, `T3 OOD`, `lambda_L`, `OOR`, `NaN`, `max_grad_norm`), `L4` raw vs calibrated matched pairs, live `R_stick` delta, wall time, NVML energy & teardown proof.
