# Brief: Build & Benchmark `Dory-2.0-4B-CrystalSpec-v7` (Stage 2 Upgrade on RTX 3080, `LPI-353`)

STRICT `H4`: ZERO Claude anywhere. ZERO paid cloud spend. ZERO Hugging Face uploads (staging ONLY under `$HOME/hf-releases/dory2-4b-crystalspec-v7/`, `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!). ZERO `git push`.

## Hardware & Admission Guard (`K-06` — MANDATORY!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for ALL PyTorch/CUDA/quantization scripts.
- Wrap EVERY GPU execution (benchmark, quantization, calibration, inference) in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- <cmd>`
- Set `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`, `FLA_TILELANG=0`.
- Initialize `cuda:0` before `reset_peak_memory_stats()`, chunk logits `< 8 GiB`, flush `STAGE2_VERDICT.json` BEFORE teardown, and verify `torch.cuda.memory_allocated() == 0` + `nvidia-smi < 50 MiB` on exit!

## Primary Inputs (ALL Already Locally Cached — ZERO Downloads!)
1. Stage-1B prototype & code: `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-stage1b/` (`2.874 GiB` W4A16, `57.58 tok/s` decode, `49.03 tok/s` w/ prefill, `4.321 GiB` peak VRAM, `80.02 W`, `1.632 J/tok`, WT2 256-tok PPL `6.7952`, `41/192` MTP-4 suffix mismatch, `67/1024` last_loop 8K seam).
2. Cached full BF16 weights: `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/`.
3. Existing Dory Stage-1B code in `Moissanite-Labs/quant` PR `#215` (check `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` or `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/` for the exact model/speculation runner scripts).
4. Recent verified blueprints:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/NEW_MODELS_PIPELINE_PLAN.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY_STAGE1B_HF_PUBLISH_RECEIPT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/verify_a3_causal_quant.py` (`A3` per-row causal quant reference).

## Engineering Mission — 4 Falsifiable Upgrades over Stage-1B Baseline
Build & benchmark in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7/` (scripts/logs/verdicts ONLY — any serialized checkpoint weights go ONLY to `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/`!):

1. **Upgrade 1 — Exact Householder-WY Lowering for Dory's 23 GDP Layers:**
   - Derive and implement exact block-WY lowering for Dory's 3 sequential rank-1 Kaczmarz/Householder sub-steps per token:
     $$S_t^{(j)} = S_t^{(j-1)}(I - \beta_j \hat k_j \hat k_j^\top) + \beta_j \hat k_j v_j^\top,\quad j=1,2,3,\ \beta_j=\sigma(b_j)\in(0,1),$$
     writing the exact $3\times 3$ lower-triangular $T$ matrix so all 3 updates fuse into one compact WY block step ($S_t = S_{t-1}(I - K T K^\top) + K T V^\top$ or exact equivalent).
   - **Kill Gate 1 (Exactness):** verify max absolute prefix error `<= 1e-11` in FP64 (CPU/GPU) and `<= 1e-5` in FP32 vs Dory's exact sequential 3-step GDP kernel! Measure real RTX 3080 latency & peak VRAM delta across all 23 GDP layers.

2. **Upgrade 2 — `CrystalSpec v7` (`C1/C2` Fisher-Tension Early-Exit + `HalfShift-Pointer` Drafter, Fixing Stage-1B's 41/192 Greedy Mismatch):**
   - Implement exact `C1` Fisher-tension gate $T_k^2 = \sum_i p_i(v_i - \bar v)^2$ + top-2 logit margin $l_{(1)} - l_{(2)}$ to dynamically decide `k=2` vs `k=4` loop exit AND exact `HalfShift-Pointer` speculation with strict greedy verification (`accept` iff exact argmax match -> **0/192 greedy mismatches** vs deterministic `k=4, M=1`!).
   - **Kill Gate 2:** `0/192` greedy mismatches (fixing Stage-1B's `41/192` bug!), real measured RTX 3080 `tok/s` (decode + prefill), accepted `tok/cycle`, peak VRAM `<= 4.5 GiB`, and real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + temperature + thermal disclaimer!

3. **Upgrade 3 — `SQ4-E8Y + FWHT + A3` Per-Row Causal Quantization Upgrade (vs Stage-1B W4A16):**
   - Quantize from cached BF16 (`nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`) using Hadamard rotation (`FWHT`) + group-128 W4A16 / `SQ4-E8Y` (pinning FP32 `A_log`, `dt_bias`, `beta`, embeddings, lm_head, norms) + `A3` per-row causal activation quant on Dory's `relu^2` MLP activations (`0` prefix logit leakage!).
   - Stage the best verified checkpoint in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/` (with `SHA256SUMS` + OpenMDW-1.1 license/attribution copied from Stage-1B — ZERO HF upload yet!).
   - **Kill Gate 3:** beat or hold parity with Stage-1B WT2 256-tok PPL (`<= 6.7952`, plus test 512/1024-tok window + matched real-task prompts), `A3` causal leakage strictly `== 0`, weight footprint `<= 3.0 GiB` (beating official `3.278 GiB` NVFP4!).

4. **Upgrade 4 — Honest `C1/C2` Adaptive-Loop PPL vs Speed Frontier:**
   - Measure the exact Pareto curve of `C1` tension threshold on WT2 PPL & `tok/s` (fixing Stage-1B's `36.4810` fixed-conditioning PPL blowup by only exiting early when tension $T_k$ is below threshold and margin is high!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7/`)
1. Clean modular Python code (`wy_gdp_lowering.py`, `crystalspec_v7_gate.py`, `quantize_dory2_v7_sq4_a3.py`, `bench_dory2_v7_rtx3080.py`) + exact CPU 3-mode verifier for WY + `C1/C2` + `A3` (`verify_dory2_v7_exact.py`, passing `-I -B`, `-I -O -B`, `-I -B -W error` byte-identically!).
2. `STAGE2_VERDICT.json` (all exact measured metrics, NVML telemetry, SHA-256s, explicit PASS/KILL per upgrade!).
3. Staged checkpoint in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/` (ONLY if Upgrade 3 passes Kill Gate 3; verify `WEIGHTS=0` in `expedition/`!).
4. Concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/DORY2_V7_STAGE2_RECEIPT.md`.
