# GPU Strike 17: Cross-Architecture Zero-FLOP Multi-Band Scale Deconvolution on `Gemma-4-E4B-IT-SphereMap-v3-LUT4`

## Scientific Question (Cross-Architecture Universality + SOP-27 Ablations)
We proved Zero-FLOP Multi-Band Scale Deconvolution on hybrid linear-attention + softmax `Dory-2.0-4B-SphereMap-v4-LUT4` (`-31.10%` WikiText-2 KL, `-28.34%` GSM8K OOD KL, `-19.83%` ARC-C OOD KL, `0 B` extra weight bytes, `0` extra inference FLOPs, bit-exact cold disk reload).

**Test universality on a completely different architecture:** Google **`google/gemma-4-E4B-it`** (pure attention + Per-Layer Embeddings + KV sharing + gated GeGLU MLP — zero linear-attention recurrence!).
- **Baseline Checkpoint (`A`):** `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/` (`model.safetensors` `6,476,741,268 B`, `LUT4 + selective W8`, `gemma4_lut4.py`, `quant_manifest.json`, baseline decode `40.34 tok/s`, `4.10 GiB` NVML peak, WikiText-2 16,384-target KL `0.06327`).
- **Teacher (`BF16`):** local offline HF cache for `google/gemma-4-E4B-it` (`HF_HUB_OFFLINE=1`).
- **Reference Implementation (for mathematical spec only — adapt cleanly to Gemma-4's layer/quantization layout):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/deliverable/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/SOP27_WHY_PEEL_GPU_STRIKE16.md`.

**DO NOT upload anything to Hugging Face or push to GitHub.** Stop after local verification and (if promoted) clean staging under `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/`.

## Pre-Registered Experimental Arms (ALL `0 B` Extra Weight Bytes, `0` Extra Inference FLOPs)
First inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/{gemma4_lut4.py,quant_manifest.json,model.safetensors}` to map every quantized linear projection's exact group-scale layout (`scales` / `scales_f16` / W8 scales + group size) and final norm weight tensor (`norm.weight`).
Calibration corpus: strictly disjoint 16K-token balanced mix (75% spaced prose / 25% code, verified zero 8-gram / 64-char overlap against ALL eval splits via `overlap.json`!).

1. **Arm A (Baseline):** Unmodified `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/model.safetensors`.
2. **Arm N (Matched Null):** Sign-flipped / group-permuted scale perturbations with identical per-tensor L2 norm and clamp bounds as the winning candidate (MUST fail: `0/24` window wins).
3. **Arm B1 (Direct Bare-Operator Transfer — Global Chunk Ridge + `KL + 0.05 NLL` Norm Fold):**
   - Exact transfer of the multi-band group-scale ridge deconvolution operator:
     $$\min_d \|e - Z d\|_2^2 + \tau \lambda_\alpha \alpha^2 + \frac{\tau \lambda_\eta}{G}\|\eta\|_2^2, \qquad d = \alpha \mathbf{1} + \eta,\ \mathbf{1}^\top \eta = 0$$
     with `s_new = dtype(s_old * clip(1 + d, 0.75, 1.25))` folded strictly into the existing scale tensor slots while marching layer outputs forward with rounded scales so quantization corrections propagate consistently through all transformer layers (including KV-sharing / Per-Layer-Embedding paths — verify exact handling of shared KV layers!).
   - Followed by zero-FLOP final `norm.weight` readout calibration (`KL + 0.05 NLL`, held-out fold-selected diagonal penalty).
4. **Arm B2 (SOP-27 Upgrade 1 — Per-Group / Per-Projection Adaptive Shrinkage):**
   - Directly tests the `SOP27_WHY_PEEL_GPU_STRIKE16.md` S3 hypothesis (`FALSE_BEDROCK_SUSPECT`): instead of locking every projection in a chunk to a single coarse grid index `(λ_α, λ_η)`, select `(λ_α, λ_η)` per projection (or via closed-form GCV / held-out CV across the ridge spectrum) on calibration folds only. Compare head-to-head against Arm B1!
5. **Arm B3 (SOP-27 Upgrade 2 — Margin-Preserving Readout Hinge on Final `norm.weight`):**
   - Directly tests the `SOP27_WHY_PEEL_GPU_STRIKE16.md` S2 hypothesis: add a top-2 logit-margin hinge term (`KL + 0.05 NLL + γ hinge`) to the existing final `norm.weight` readout fit (selecting `γ` strictly on held-out calibration folds; `0` extra bytes, `0` extra FLOPs). Measure whether it improves exact-16-token greedy continuation match on GSM8K and ARC-Challenge without regressing KL or PPL!

Select the winning arm (`B1`, `B2`, or `B3` / `B2+B3`) strictly on held-out calibration validation folds (NEVER on test splits!), and disclose ALL evaluated arms in `results/audit.json` (zero cherry-picking!).

## Evaluation Suite (Disjoint Held-Out Splits)
1. **WikiText-2:**
   - 8 × 256-token matched windows (for per-window win count, KL, PPL, Top-1 vs BF16) AND
   - 32 × 512 = 16,384-target benchmark matching `[REDACTED_SECRET:unix_home_path]/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/FINDINGS.md` (`KL = 0.06327`, `PPL = 77.918`, `Top-1 = 90.09%`) so results compare directly apples-to-apples!
2. **GSM8K (OOD Math):** 8 × 256-token windows (KL, PPL, Top-1, per-window wins) + 8 prompts × 16 tokens exact greedy continuation match vs BF16.
3. **ARC-Challenge (OOD Reasoning):** 8 × 256-token windows (KL, PPL, Top-1, per-window wins) + 8 prompts × 16 tokens exact greedy continuation match vs BF16.
4. **Cold Paired Decode Speed & Real NVML Telemetry:** Interleaved cold decode runs (`A` vs Winner, 128-256 tok, 100 Hz NVML sampling): report `tok/s`, paired median `%` delta, `PyTorch peak MiB`, `NVML peak MiB`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, plus the verbatim uncontrolled-laptop disclaimer.

## Pre-Registered Kill Gates (For `PROMOTE` Verdict)
- **K-1 (Zero-Overhead Invariance):** `model.safetensors` exact byte delta == `0 B` (`6,476,741,268 B`), 100% identical keys/shapes/dtypes/metadata, `0` NaN/Inf, `0` extra inference FLOPs, paired decode speed `>= 98.5%` of Baseline A, NVML peak `<= 5.8 GiB`.
- **K-2 (Cross-Architecture Fidelity):** Winning arm achieves `>= 20.0%` KL reduction on WikiText-2 (both 8×256 and 16,384-target), `>= 15.0%` KL reduction on GSM8K OOD, `>= 12.0%` KL reduction on ARC-Challenge OOD, `>= 22/24` window wins across the 3 splits (`8/8` preferred), Matched Null `0/24` wins, and WikiText-2 PPL `<=` Baseline A (no PPL regression).
- **K-3 (Bit-Exact Cold On-Disk Reload):** Save winning `model.safetensors`, reload in a fresh cold process, verify `max_abs_logit_diff == 0.0` (exact SHA-256 logit match) across all 3 splits!
- **K-4 (Staging, R4 Parity & Hygiene — ONLY if K-1..K-3 PASS):**
  - Stage complete HF package at `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv/` (ZERO `.safetensors`/`.bin`/`.pt` weights inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
  - Copy/preserve `LICENSE`, `NOTICE`, `NOTICE_UPSTREAM_LICENSE.txt` (upstream Gemma Terms + Apache-2.0 for our code), tokenizer files, `config.json`, `gemma4_lut4.py`, `quant_manifest.json`, cold `test_cpu.py` (RC=0 in `-I -B`, `-I -O -B`, `-I -B -W error`), cold `verify_gpu.py` (RC=0, `max_abs_logit_diff == 0.0`, `cleanup_bytes == 0`, post-exit `nvidia-smi < 50 MiB`), and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` with proper HF YAML front-matter, real NVML fields, verbatim uncontrolled-laptop disclaimer, zero em dashes, zero `[REDACTED_SECRET:unix_home_path]`, zero internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `GPU_STRIKE`, `K-1..K-4`), and pass `verify_apros_gate.py --dupes --strict README.md` -> `0/0`.
  - If K-1..K-3 FAIL, return an honest `FALSIFIED` or `PARTIAL/FRAGILE` verdict with the exact minimal obstruction / failure mode (and do NOT stage an unpromoted HF release).

## Mandatory Host Guard & 8 GiB VRAM Discipline (`K-06`)
1. Python binary: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
2. Wrap EVERY GPU invocation in:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- <cmd>`
   (NEVER hold full BF16 teacher + full LUT4 model in VRAM simultaneously on this 8 GiB RTX 3080 — stream BF16 teacher layers / activations on CPU or one-layer-at-a-time on GPU, chunk logits `< 8 GiB`, flush JSON receipts before teardown, confirm `torch.cuda.memory_allocated() == 0` and post-exit `nvidia-smi < 50 MiB`!).
3. Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/`. Place reproducible code/receipts (ZERO weights, ZERO `__pycache__/`) in `deliverable/` with its own `SHA256SUMS` and `test_invariants.py` (3 R4 modes RC=0).
4. Write concise executive report (<= 80 lines, `apros --dupes --strict` `0/0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md`
   including verdict (`PROMOTE` / `PARTIAL/FRAGILE` / `FALSIFIED`), full arm table (A, N, B1, B2, B3), cold disk-reload proof, NVML telemetry, SHA-256 of `model.safetensors` & `SHA256SUMS`, and R4/`apros` receipts.
