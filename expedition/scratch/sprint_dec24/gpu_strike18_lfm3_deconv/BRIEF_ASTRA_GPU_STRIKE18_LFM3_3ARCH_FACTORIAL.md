# GPU Strike 18: Third-Architecture Universality + Causal 2×2 Norm-vs-Scale Factorial on `LiquidAI/LFM3-1.7B` (Zero-FLOP Multi-Band Scale Deconvolution)

## Scientific Goal (3-Architecture Universality + Killing the Norm-PPL Confound)
We have now proved Zero-FLOP Multi-Band Scale Deconvolution (`0 B` extra weight bytes, `0` extra inference FLOPs, bit-exact cold disk reload) on TWO distinct architecture families:
1. **NVIDIA `Dory-2.0-4B`** (hybrid linear-attention + softmax, 4-pass recurrent cavity): `-31.10%` WikiText-2 KL, `-28.34%` GSM8K KL, `-19.83%` ARC-C KL (`24/24` wins, Null `0/24`).
2. **Google `Gemma-4-E4B-IT`** (pure attention + Per-Layer Embeddings + KV sharing): `-21.52% / -20.61%` WikiText-2 KL, `-18.26%` GSM8K KL, `-15.28%` ARC-C KL (`23/24` + `32/32` wins, Null `0/24`).

**Now test BOTH critical scientific questions on a THIRD distinct architecture family (`LiquidAI/LFM3-1.7B` — hybrid gated short-convolution + GQA attention, locally cached offline!):**
1. **3-Architecture Universality:** Does the exact same bare operator (64-column group-ridge FP16 scale deconvolution folded into existing FP16 scale slots) slash KL across WikiText-2, GSM8K (OOD), and ARC-Challenge (OOD) on a **gated-convolution + attention** hybrid model at `0 B / 0 FLOPs`?
2. **Causal 2×2 Norm-vs-Scale Factorial (Directly Answering `SOP27_WHY_PEEL_GPU_STRIKE17.md`):** On Gemma-4-E4B-IT, our Why-Peel proved `N` (which kept `B3`'s `norm.weight`) dropped PPL while exploding KL `+82.8%`, leaving a PPL confound unless we isolate scales vs norm. Here we run ALL FIVE clean causal arms on identical frozen test splits:
   - **`Arm A` (Baseline LUT4):** Clean per-64-col FWHT/SphereMap 4-bit LUT4 quantization of `LiquidAI/LFM3-1.7B` (all linear projections quantized to 4-bit LUT4 with per-64-column FP16 scales `scales_f16`, embeddings/lm_head/conv1d/norms kept in BF16; fast clean custom loader + `safetensors` checkpoint so total size is compact and inference is fast on RTX 3080).
   - **`Arm N_scale` (PURE Scale-Only Matched Null — UNTOUCHED `norm_A`!):** Sign-flipped scale deltas with identical per-tensor L2 norm and `[0.75, 1.25]` bounds as `Arm S`, with **ZERO edit to `norm.weight`**. Completely eliminates the norm confound!
   - **`Arm S` (PURE Scale-Only Deconvolution — UNTOUCHED `norm_A`!):** Shared-input multi-band group-ridge FP16 scale deconvolution ONLY (`min_d ||e - Zd||² + τ λ_α α² + (τ λ_η / G)||η||²`, `d = α1 + η`, `1ᵀη = 0`, 4-fold CV over 12-point grid, forward-marching rounded FP16 scales across all conv+attention layers), with **ZERO edit to final `norm.weight`**! Measures the **100% pure scale-deconvolution KL, PPL, Top-1, and greedy continuation effect**!
   - **`Arm R` (PURE Norm-Only Readout — UNTOUCHED `scales_A`!):** Final `norm.weight` calibration (`KL + 0.05 NLL`, held-out fold-selected diagonal penalty) on untouched `Arm A` scales. Isolates the pure readout effect!
   - **`Arm S+R` (Full Scale Deconvolution + Final `norm.weight`):** Full zero-FLOP pipeline (combining `Arm S` scales + final `norm.weight` readout fit, also comparing `γ=0` vs margin hinge `γ` on calibration validation fold before test scoring!).

**DO NOT upload to Hugging Face or push to GitHub.** Stop after full verification and (if promoted) clean local HF staging under `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/`.

## Calibration & Evaluation Protocol (Zero Overlap, Disjoint Held-Out Splits)
- **Teacher (`BF16`):** local offline HF cache for `LiquidAI/LFM3-1.7B` (`HF_HUB_OFFLINE=1` — check `config.json` and architecture files first; if `trust_remote_code` or native `transformers` handles `Lfm2`/`Lfm3`, verify offline load cleanly in `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`).
- **Calibration Corpus:** 64 × 256 = 16,384 targets (48 fit windows + 8 readout-selection windows + 8 arm-selection windows; 75% spaced WikiText-2 train prose / 25% code, verified **0 shared 8-grams and 0 shared 64-char spans** against ALL test splits in `overlap.json`!).
- **Held-Out Test Splits (identical design to Strikes 16–17):**
  1. **WikiText-2 2K:** 8 × 256 targets (KL, PPL, Top-1 vs BF16, per-window wins).
  2. **WikiText-2 16K:** 32 × 512 = 16,384 targets (KL, PPL, Top-1 vs BF16, per-window wins).
  3. **GSM8K (OOD Math):** 8 × 256 targets (KL, PPL, Top-1, per-window wins) + 8 prompts × 16 tokens exact greedy continuation match vs BF16.
  4. **ARC-Challenge (OOD Reasoning):** 8 × 256 targets (KL, PPL, Top-1, per-window wins) + 8 prompts × 16 tokens exact greedy continuation match vs BF16.
- **Cold Paired Decode Speed & Real NVML Telemetry:** 3 alternating cold pairs (`Arm A` vs Winning Arm, 128–256 cached decode steps, 100 Hz NVML sampling): `tok/s`, median paired `%` delta, `PyTorch peak MiB`, `NVML peak MiB`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + verbatim uncontrolled-laptop disclaimer.

## Pre-Registered Kill Gates (Strict Law-4 Accountability)
- **K-1 (Zero-Overhead Invariance):** Winning Deconv `model.safetensors` exact byte delta vs Baseline LUT4 `Arm A` == `0 B`, byte-identical safetensors header (keys/shapes/dtypes/metadata), `0` NaN/Inf, `0` extra inference FLOPs, paired decode speed `>= 98.5%` of `Arm A`, NVML peak `<= 5.8 GiB`.
- **K-2 (Pure Scale-Only & Full Fidelity — NO Norm Confound!):**
  - **Pure Scale-Only `Arm S` (untouched `norm_A`!)** MUST independently achieve `>= 15.0%` KL reduction on WikiText-2 (both 2K and 16K), `>= 15.0%` KL reduction on GSM8K OOD, `>= 12.0%` KL reduction on ARC-C OOD, AND `>= 20/24` short-window wins vs `Arm A`!
  - **Pure Scale-Only Matched Null `Arm N_scale` (untouched `norm_A`!)** MUST win **`0/24`** short windows on KL (and confirm whether PPL also degrades when `norm` is untouched!).
  - **Winning Arm (`Arm S` or `Arm S+R`, selected strictly on calibration validation windows 56–63 before touching test!)** achieves `>= 18.0%` WikiText-2 KL reduction, `>= 15.0%` GSM8K KL reduction, `>= 12.0%` ARC-C KL reduction, `>= 22/24` short-window wins, and zero WikiText-2 PPL regression vs `Arm A`.
- **K-3 (Bit-Exact Cold Disk Reload):** Reload saved winning `model.safetensors` in a fresh cold subprocess -> `max_abs_logit_diff == 0.0` (exact logit SHA-256 match across all 4 test splits!).
- **K-4 (Staging, R4 Parity & `apros` Hygiene — ONLY if K-1..K-3 PASS):**
  - Stage complete HF model release at `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` (preserving upstream Liquid AI / LFM3 license + `NOTICE_UPSTREAM_LICENSE.txt` verbatim from the cached upstream snapshot, clean loader, `test_cpu.py` RC=0 in all 3 R4 modes, `verify_gpu.py` RC=0 with `max_abs_logit_diff == 0.0`, `cleanup_bytes == 0`, post-exit `< 50 MiB`, `SHA256SUMS` 100% OK, `README.md` with HF YAML front-matter, real NVML fields, verbatim disclaimer, `verify_apros_gate.py --dupes --strict` `0/0`, zero internal IDs/host paths/em dashes, ZERO weights in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
  - If `LiquidAI/LFM3-1.7B` fails K-1..K-3 (or has an incompatible offline loader), report an honest `FALSIFIED` / `PARTIAL/FRAGILE` verdict with the exact minimal obstruction!

## Mandatory Host Guard & 8 GiB VRAM Discipline (`K-06`)
1. Python binary: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1`.
2. **CRITICAL:** Concurrent Lean workers may temporarily hold the host guard lock (`HEAVY_LEAN_CONFLICT`). Wrap EVERY GPU run in:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900 -- <cmd>`
   (If the guard returns RC=2 transiently, sleep 5s and retry cleanly; never bypass the guard!)
3. Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/`. Keep `deliverable/` weight-free (`0` `.safetensors`/`.bin`/`.pt`), `SHA256SUMS` 100% OK, `test_invariants.py` RC=0 in all 3 R4 modes.
4. Write concise executive report (<= 80 lines, `verify_apros_gate.py --dupes --strict` `0/0` using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/ASTRA_GPU_STRIKE18_LFM3_REPORT.md`
   including verdict, full 5-arm causal factorial table (`A`, `N_scale`, `S`, `R`, `S+R`), exact norm-vs-scale causal decomposition (`ΔKL`, `ΔNLL`, `ΔPPL`, Top-1, greedy), 3-architecture summary table (Dory vs Gemma-4 vs LFM3), cold disk reload proof, NVML telemetry, and checksums.
