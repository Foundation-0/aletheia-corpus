# CrystalSpinor-1 (`L6`) Split-Channel Direct Hypothesis Test (3 Seeds on RTX 3080)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
Stage-2B just uncovered an extraordinary **Double Dissociation** across identical 147M-token runs (`1,200` updates x 3 seeds):
- **`L4` (`gamma=0` Hyperbolic + Direct-Residual Ewald):** `256 bpb = 2.7634`, `1024 bpb = 2.7684` (`-1.073 bpb` over RoPE!), **4x OOD T2 Recall Gap = `+14.974 pp`** (`3.03x` RoPE's `+4.948 pp`!), but T3 OOD = `36.46%` (chance).
- **`L2` (`gamma!=0` Chiral Precession, NO Ewald):** **T3 Hierarchical OOD = `72.79%`** (`+37.5 pp` over RoPE `35.29%`!), `1024 bpb = 2.8926`, but T2 Recall Gap = `+0.000 pp` (chance).
- **`L1` (Coupled `gamma!=0` + Ewald in series):** Destructive interference kills BOTH (`T2 = -0.781 pp`, `T3 = 39.71%`).

**Hypothesis (`L6` Parallel Split-Channel `CrystalSpinor-1`):**
Decouple the two Lie-group mechanisms into **parallel non-interfering head channels** inside each block — ZERO series coupling of chiral `gamma!=0` into Ewald keys/queries:
- **Channel A (Associative Hyperbolic Memory — half of spheres/heads, `gamma = 0` strictly!):** Runs hyperbolic `gamma = 0` Spinor-WY + `ewald_k_conv` (`[1,0]` lag-1) / `ewald_qv_conv` + `ewald_delta_triton` (`beta.bias = -2.0`) + direct residual readout into the workspace (`0` phase scrambling of keys/queries!).
- **Channel B (Chiral Hierarchical Clock — other half of spheres/heads, `gamma = 2*tanh(raw/2)`):** Runs chiral `gamma != 0` Spinor-WY with NO Ewald perturbation (`0` associative write noise corrupting the `S^2` phase counter!), projecting cleanly via its own isometric `SO(3)` / Hopf readout into the outer workspace residual!
- Both channels read from the outer workspace residual `x`, run in parallel with **zero cross-contamination between Channel B's chiral state and Channel A's Ewald keys/queries**, and sum cleanly into the output residual!

## 0. Mandatory First Reads
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE2B_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v2b.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage2b_rtx3080.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE2B_VERDICT.json`

## 1. Environment & Non-Negotiable Rules
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (Triton 3.9.0, PyTorch 2.15.0+cu132, RTX 3080 8 GiB VRAM).
- **ALL GPU commands MUST be wrapped with:**
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1 CUDA_VISIBLE_DEVICES=0 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds 900 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- **WEIGHTS=0 in `expedition/`**: NEVER leave weight files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **0 bare `assert`s** (explicit `RuntimeError` guards for `-I -O -B` parity).
- **STRICT `0 B` TEARDOWN:** Notice Stage-2B left `512 B` allocated (`2 MiB` reserved) before exit! Find and eliminate that residual tensor reference (e.g. cached module buffer / global scalar / `del` before `gc.collect(); torch.cuda.empty_cache()`) so BOTH `torch.cuda.memory_allocated() == 0` AND `torch.cuda.memory_reserved() == 0` AND NVML `<50 MiB` pass cleanly INSIDE the main script!
- **DO NOT overwrite Stage-2B files** — create `crystalspinor_l6_split.py`, `test_l6_split_cpu.py`, and `run_l6_split_rtx3080.py`.
- **ZERO Lean builds**, **ZERO git pushes/PRs**, **ZERO cloud spend**.

## 2. Exact Protocol (Strict 1:1 Parity with Stage-2B!)
1. **Exact Match to Stage-2B Training & Evaluation:**
   - Reuse the **EXACT SAME** 3 seeds `{101, 202, 303}`, exact same T1/T2/T3 data generators, exact same `1,200` updates (`400` T1 + `400` 8-query T2 + `400` T3), `BATCH=MICRO=32`, `T=256`, `4x` OOD `T=1024`, `n=256` held-out eval sets, and matched parameter count (`<= 5%` of Stage-2B `L1`/`L3`/`L4`!).
   - Keep ALL Zero-OOR Bit-Format Theorem guarantees (`Q4.11` Ewald, `Q2.14` spheres, `R = 1 - 2^{-14}` PCS, direct-endpoint `pow2` linear) so `OOR == 0` and `NaN/Inf == 0`!
   - Keep `gate <= 0.35`, unit-L1 conv clamp `<= 1.0`, `gamma_B = 2*tanh(raw/2)`, `gamma_A === 0.0` (exact zero!), `ewald_beta.bias = -2.0`!
   - **Important detail on channel isolation:** Channel A (`gamma = 0`) owns its own `S^2` spheres + Ewald bank + direct residual; Channel B (`gamma != 0`) owns its own `S^2` spheres + chiral PCS-WY (NO Ewald!) + `SO(3)` exit into workspace! Verify in `test_l6_split_cpu.py` that perturbing Channel B's `gamma` produces **EXACT `0.0` change** in Channel A's single-step Ewald keys/queries/reads!
2. **Phase A (CPU `3x -I` Verify):**
   - Run `test_l6_split_cpu.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES=""`): verify param parity, exact channel isolation (`d(ewald_read)/d(gamma_B) == 0` single-step), step-0 `lambda_init < -0.25`, `E0..E5` invariants, and `0` bare `assert`s.
3. **Phase B (3-Seed RTX 3080 Run — ONLY 3 runs = ~3-4 minutes GPU time!):**
   - Run `run_l6_split_rtx3080.py` across seeds `{101, 202, 303}` via `host_resource_guard.py`.
   - Measure and report side-by-side against Stage-2B's exact `L1`, `L2`, `L3` (RoPE), and `L4` 3-seed means:
     - `tok/s`, `256 bpb`, `1024 bpb`, `Δ1024`,
     - `T2` `R1`, `Perm`, `Decoy`, **`Gap pp = R1 - Perm`** (target: recover `L4`'s `+14.97 pp` vs RoPE `+4.95 pp`!),
     - **`T3 OOD`** (target: recover `L2`'s `72.79%` vs RoPE `35.29%` & `L4` `36.46%`!),
     - `lambda_L` (total + Channel A vs Channel B!), `OOR` total (`0` target), `NaN/Inf` (`0` target), `max ||g||`, `Q1.15` (`nearest`/`truncate`/`feedback` + `R_stick`), `w8a8` degradation, `E0..E5`, real NVML power/energy, and **`0 B` allocated / `0 B` reserved / `0 MiB` NVML teardown**!
   - Save `L6_SPLIT_VERDICT.json`, `CRYSTALSPINOR_L6_SPLIT_REPORT.md`, and concise `<=30L` receipt:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_L6_SPLIT_RECEIPT.md`
     (with explicit side-by-side table of `L3 RoPE` vs `L4` vs `L2` vs `L1` vs **`L6 Split-Channel`**!).
