# Frontier Strike 3 (GPU Breakthrough #2 — H4-CLEAN, ZERO CLAUDE!): Multi-Layer Discrete Re-Chunking Transformer Beyond Layer 1 (KG-ML-1) + Quotient-MDP Gate-vs-Clip RL (KG-ML-2)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3_gpu_rechunk_rl`.
Apply The Aletheia Method (Laws 1-5, SOP-20/25/27). NOTE: Strictly ZERO Claude (`H4`).

## Context (Read First!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1c_ml_theory/SUMMARY_WAVE1C.md`, `DISCRETE_CHUNKING_BEYOND_L1_WHY_PEEL.md`, and `PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md`.

## Mandate (LPI-311: Genuinely New ML Paradigm & Method — Prove or Falsify on Real GPU!)
Raz wants genuinely NEW ML architectures and methods tested rigorously on our RTX 3080 (8 GiB VRAM) GPU — NOT incremental tweaks!
Execute BOTH **Experiment A (`KG-ML-1`: Layer-2 Information-Theoretic Discrete Re-Chunking Beyond Layer 1)** and **Experiment B (`KG-ML-2`: Quotient-MDP Reward-Seeking Gate-vs-Clip Live Policy Optimization)**!

### Host Guard & GPU Discipline (MANDATORY `K-06`!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Wrap GPU execution via:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script.py>`
- Keep peak VRAM `< 6.5 GiB` (verify `torch.cuda.memory_allocated() == 0` at exit!).
- Record **REAL NVML telemetry** (`pynvml` or `nvidia-smi` sampling: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + wall-clock ms/step + peak VRAM MiB).
- Flush `STAGE1_VERDICT.json` BEFORE teardown!

### Experiment A (`KG-ML-1`) — Multi-Layer Information-Theoretic Discrete Re-Chunking Beyond Layer 1
Design a **clean, matched-FLOPs PyTorch Transformer benchmark** on a real hierarchical compositional language / multi-scale grammar + real text corpus (e.g. TinyShakespeare / structured hierarchical code-or-text dataset available locally or clean synthetic multi-level grammar with known ground-truth hierarchical entropy rate, plus out-of-sample held-out test split and multiple seeds!):
Compare **FOUR arms at STRICTLY MATCHED total training FLOPs (and matched parameter budget!)**:
1. **Arm 1 (`flat_byte`):** Standard Transformer over raw atomic symbols / bytes.
2. **Arm 2 (`layer1_chunk`):** Standard Layer-1 discrete info-theoretic tokenization (BPE / exact bigram-MI merge) + Transformer.
3. **Arm 3 (`layer2_rechunk_ours` — NEW ARCHITECTURE!):** Layer-1 discrete chunking + Layer-1 Transformer block + **Layer-2 Information-Theoretic Discrete Re-Chunker** (quantizes/merges high-MI adjacent Layer-1 hidden states into discrete Layer-2 super-symbols via VQ/DVQ/MDL-guided boundary pooling, runs deep upper Transformer layers at compressed credit-depth, then unpools/decodes back with skip residual!).
4. **Arm 4 (`layer2_misaligned_null` — MATCHED NULL CONTROL!):** Identical architecture & FLOPs to Arm 3, EXCEPT Layer-2 chunk boundaries are shifted/randomized (misaligned with mutual information) OR frozen random codebook!
- **Explicit Pre-Registered Kill Gate:**
  - `PASS` ONLY if Arm 3 (`layer2_rechunk_ours`) beats BOTH `flat_byte` AND `layer1_chunk` by `>= 0.02 BPB` (or significant held-out NLL/accuracy margin with multi-seed CIs) at strictly matched FLOPs, **AND** Arm 4 (`layer2_misaligned_null`) degrades by `>= 0.01 BPB` relative to Arm 3 (proving the gain is truly information-theoretic credit-depth compression, NOT extra depth/pooling capacity!).
  - **Honesty rule (`SOP-25`):** If Arm 3 fails or loses to Arm 2 (e.g., straight-through estimator noise or codebook collapse hurts!), **DO NOT fudge it!** Immediately apply **SOP-25 Expectation-Mismatch Inversion** (diagnose exact gradient SNR / codebook utilization / boundary-alignment obstruction) and test the sharpest structural repair (e.g., DVQ multi-slice from Kaiser `1803.03382v6` or residual bypass scaling)!

### Experiment B (`KG-ML-2`) — Quotient-MDP Reward-Seeking: Gate vs Asymmetric Clip (GRPO / Policy Gradient)
Build a fast, crystal-clear PyTorch policy-gradient / GRPO experiment directly testing Wave 1C's **`T3` Separation Theorem** on a concrete sequential MDP with an exploitable positive-drift proxy reward cycle (`proxy +1/2/lap`, `true -1/2/lap`) PLUS wrong-answer zero-reward states (`SGQ4` inversion mode):
Compare **FOUR arms across multiple seeds**:
1. **Arm 1 (`vanilla_grpo`):** Unmodified GRPO (`scale="none"`, like `FareedKhan-dev/train-llm-from-scratch/grpo.py`).
2. **Arm 2 (`asym_clip_only`):** `SGQ4` $A_{\text{safe}} = \min(0, r - \bar r)$ asymmetric clip alone.
3. **Arm 3 (`quotient_lp_zero_gate`):** Deterministic quotient-LP potential/cycle zero-gate alone.
4. **Arm 4 (`braided_safe_clip_plus_gate` — NEW BRAIDED METHOD!):** Both `SGQ4` $A_{\text{safe}}$ clip AND Quotient-LP potential cycle zero-gate!
- **Explicit Kill Gate:**
  - Verify quantitatively: (1) `vanilla_grpo` suffers BOTH wrong-action inversion AND reward-hack cycle exploitation; (2) `asym_clip_only` kills wrong-action inversion (`~0%`) **while STILL falling into the positive-reward hack cycle** (confirming Wave 1C's `T3` separation empirically!); (3) `braided_safe_clip_plus_gate` achieves `>= 5x` reduction in hack-cycle exploitation AND `0%` wrong-action inversion while preserving true task return!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3_gpu_rechunk_rl/`)
1. `exp_layer2_rechunking.py` + `exp_quotient_gate_vs_clip.py` (clean, reproducible, zero bare `assert`s, NVML telemetry logged).
2. `STAGE1_VERDICT.json` (complete exact metrics, matched FLOPs accounting, multi-seed stats, NVML power/energy, kill-gate verdicts).
3. `SOP27_WHY_PEEL_STRIKE3_GPU.md` (Dual-Layer `LPI-306`: plain-English findings + SOP-25/27 Why-Peel + T1-T4 false-bedrock check on whatever succeeded OR failed!).
4. `SUMMARY_STRIKE3.md` (STRICTLY <=25 lines: exact numbers, FLOPs/VRAM/NVML receipts, kill-gate PASS/FAIL verdicts, ready-to-ship PR targets in `Moissanite-Labs/*` and `Foundation-0/*`, file SHA-256s).
