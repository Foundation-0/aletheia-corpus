You are a frontier ML quantization theorist and CUDA/Triton kernel engineer running on an NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, 31 GiB RAM, `HF_HUB_OFFLINE=1`).

### The Core Scientific Mystery (SOP-25 Expectation-Mismatch Inversion!)
On `Spark-X2.6-4B`, cross-silicon experiments just revealed a startling inversion:
- **`H_64` `IH-4` (4.25 bpw):** higher matrix weight SQNR (**`22.35 dB`**), yet **+2.00 PPL loss** (`42.27` vs BF16 `40.27`, logit RMSE `0.5153`), slower decode (`55.52 tok/s` Metal).
- **`H_64 + D_64 + LS3` rotated `LUT4` (4.25 bpw):** **`-1.44 dB` LOWER matrix weight SQNR (`20.91 dB`)**, yet **NEAR-LOSSLESS `+0.06` PPL (`40.33` vs BF16 `40.27` — 33x smaller PPL loss!!)** AND **`1.53x` FASTER & `1.53x` LOWER ENERGY** (`84.76 tok/s` Metal)!

Meanwhile on our RTX 3080 just now:
- **`Gemma-4-E4B-it` `H_64 IH-4`:** hit `30.695 tok/s` in `2,931 MiB` VRAM with `22.365 dB` mean SQNR, yet Chat PPL rose from `79.65` to `98.16` (`KL 0.342 nats`).
- **`Qwen3.5-9B` `H_64 IH-4`:** hit `20.173 tok/s` in `6,205 MiB` VRAM with `22.346 dB` mean SQNR, yet failed P2 (`3x+7=28 -> 9` instead of `7`).

### Your Mission (Civilization-Scale Consumer-Hardware AI Breakthrough!)
1. **Part 1 — Isolate the EXACT Mathematical Mechanism (`1 equation`, falsifiable ablation!):**
   - First inspect the exact `IH-4` vs `LUT4` (`LS3` / `H_64 + D_64`) definitions from our local repos (`$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/`, `$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4/qwen35_spheremap.py`, `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4/gemma4_spheremap.py`, and if helpful `$HOME/Projects/expedition/scratch/sprint_dec24/` or `Moissanite-Labs/quant#223` via `gh` only if needed, or exact Lloyd-Max / NF4 / LS3 16-level codebook!).
   - Run a clean 2x2x2 factorial ablation on **real `Spark-X2.6-4B` AND `Gemma-4-E4B-it` weights** (cached locally under `$HOME/.cache/huggingface/hub/`!) isolating:
     - Factor A: **Rotation (`H_64` alone vs `H_64 + D_64` random Rademacher sign flips)**
     - Factor B: **Codebook (`IH-4` uniform/integer grid vs optimal Gaussian `LUT4` / `NF4` / `LS3` 16-level codebook vs unbiased/variance-preserving rescaled `IH-4` & `LUT4`)**
     - Factor C: **Scale estimator (absmax vs RMS/MSE-optimal vs exact variance-preserving $\alpha = \frac{\langle w, q \rangle}{\|q\|^2}$ / unbiased 1st+2nd moment matching!)**
   - Measure **BOTH** unweighted weight SQNR (`dB`) **AND** **activation-weighted error** $\|(\hat{W}-W)X\|_F$, **gain/shrinkage bias** $\frac{\langle \hat{W}x, Wx \rangle}{\|Wx\|^2} - 1$ (layer-by-layer norm drift across all 36/42 layers!), **KL divergence from BF16**, **Chat/WT2 PPL**, and **Top-1 agreement**!
   - **Falsify our hypotheses cleanly:** Prove in 1 exact equation WHY a `-1.44 dB` lower-MSE quantizer can beat `IH-4` by 33x in PPL (is it multiplicative layerwise variance shrinkage $\prod_{\ell=1}^L (1 - \epsilon_\ell)$ when using unadjusted MSE/absmax scales, coherent Walsh bias eliminated by `D_64`, or Gaussian tail clipping?!) — AND check whether **exact closed-form variance-matched / optimal-codebook `H_64 + D_64 + LUT4` (or bias-corrected `IH-4`)** dominates BOTH on SQNR, PPL, AND speed!!

2. **Part 2 — Build & Benchmark the Fused RTX 3080 Triton `H_64 + D_64 + LUT4` (and/or Winning Optimal Codec) GEMV Kernel:**
   - Write a razor-fast **fused activation-`D_64`-`H_64` + 16-entry register-LUT4 Triton GEMV kernel** (`lut4_fused_gemv`) — zero intermediate BF16 materialization, zero extra HBM pass!
   - Verify exact kernel parity (`FP32 max abs err < 2e-5`, `BF16 min cosine > 0.99999`) across all shapes & `M in {1, 2, 5, 17}`, `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s).
   - Benchmark **HEAD-TO-HEAD on RTX 3080 Laptop 8 GiB** (wrapped in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500`, 100 Hz NVML `UNCONTROLLED_LAPTOP_NOT_CLAIMED`):
     - **`Gemma-4-E4B-it`** (42L): `BF16 streamed` vs existing `H_64 IH-4` (`30.70 tok/s`, `98.16` PPL, `KL 0.342`) vs our **NEW Winning Fused `H_64+D_64+LUT4` (or Moment-Matched Codec)**! Measure tok/s, peak board VRAM, J/tok, Chat PPL, Top-1, KL, P1-P5!
     - **`Qwen3.5-9B`** (32L): `BF16 streamed` vs existing `H_64 IH-4` (`20.17 tok/s`, `10.19` PPL, `4/5` P1-P5 — **TEST WHETHER IT FIXES P2 `3x+7=28 -> 7` (`5/5`!) AND BOOSTS SPEED ABOVE `25-30 tok/s`!!**)!
     - **`Spark-X2.6-4B`** (36L): `BF16` vs existing `IH-4` vs NEW Fused `H_64+D_64+LUT4` on RTX 3080 (direct cross-silicon comparison with M1 Max `84.76 tok/s`, `40.33` PPL!!)!

3. **Discipline (`K-06` & `WEIGHTS=0`):**
   - Put any temporary quantized checkpoints under `/tmp/lut4_inversion_bench/` and DELETE them cleanly before finishing (OR if the new `Gemma-4-E4B` / `Qwen3.5-9B` codec decisively beats `IH-4` on BOTH quality AND speed, save the winning artifact cleanly under `$HOME/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` — NEVER inside `$HOME/Projects/expedition/`!).
   - Verify GPU teardown cleanly (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike3_lut4_inversion/FINDINGS_LUT4_INVERSION.md` (`<= 42` lines) containing:
- The **1-equation exact mechanism proof** explaining the `-1.44 dB` SQNR vs `33x` PPL inversion + 2x2x2 ablation table (weight SQNR, activation shrinkage bias, PPL, KL, Top-1).
- Head-to-head RTX 3080 Triton benchmark table across **`Spark-X2.6-4B`**, **`Gemma-4-E4B-it`**, and **`Qwen3.5-9B`** (tok/s, VRAM, NVML W & J/tok, PPL, KL, Top-1, P1-P5).
- Kernel parity & `3x R4` SHA-256 + GPU cleanup proof.
- Exact recommendation: should SphereMap v3 standardize on `H_64+D_64+LUT4` (or moment-matched `IH-4`/`LUT4`) across CUDA + Metal?
