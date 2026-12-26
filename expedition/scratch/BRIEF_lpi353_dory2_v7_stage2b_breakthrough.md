# Brief: `Dory-2.0-4B-CrystalSpec-v7` Stage 2B — SOP-25 Fix for Parallel-Verified Lossless Speculation + Sub-6.795 PPL Compact Quantization (`LPI-353`)

STRICT `H4`: ZERO Claude anywhere. ZERO downloads (`HF_HUB_OFFLINE=1`). ZERO paid cloud spend. ZERO HF uploads (staging ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/`, `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!). ZERO `git push`.

## Hardware & Admission Guard (`K-06` — MANDATORY!)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for ALL PyTorch/CUDA runs.
- Wrap EVERY GPU execution in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- <cmd>`
- Set `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`, `FLA_TILELANG=0`.
- Init `cuda:0` before `reset_peak_memory_stats()`, flush `STAGE2B_VERDICT.json` BEFORE teardown, verify `torch.cuda.memory_allocated()==0` and `nvidia-smi < 50 MiB` on exit!

## SOP-25 Diagnosis from Stage 2 (`DORY2_V7_STAGE2_RECEIPT.md`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/DORY2_V7_STAGE2_RECEIPT.md` and inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-stage1b/`.
Stage 2 uncovered THREE exact prototype frictions that kept us from beating Stage-1B (`57.58 tok/s` decode, `6.7952` WT2-256 PPL, `2.874 GiB` weights, `41/192` MTP-4 greedy mismatch):
1. **Why strict `HalfShift-Pointer` ran `38.29` vs `54.33 tok/s` despite emitting `2.380 tok/cycle`:** it verified proposals **serially (`M=1` per draft token)** instead of ONE **batched parallel `M=K+1` verification pass** with exact GDP/conv/KV state rollback!
2. **Why Upgrade 3 payload bloated to `5.044 GiB`:** embeddings & `lm_head` were forced to **FP32 (`3.0 GiB` alone!)** instead of **BF16** (`1.5 GiB`, matching Stage-1B!) while pinning ONLY the tiny scalar/norm tensors (`A_log`, `dt_bias`, `beta`, norms — `< 5 MiB` total) in FP32!
3. **Why Upgrade 3 WT2 PPL degraded (`7.0979` vs `6.7952`):** applying `H8 FWHT` across `relu^2` (`90%+` exact-zero sparse) weights + hard-clipped `Q1.15` (`[-1, 1]`) on unbounded squared `relu^2` activations destroyed exact zeros and clipped spikes!

## Engineering Mission — Two Surgical Breakthrough Strikes (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7_stage2b/`)

### Strike A — True Batched Parallel-Verify Lossless Speculation (Beating `57.58 tok/s` with `0/192` Greedy Mismatches!)
1. Build exact **parallel `M=K+1` batched verification** (testing `K=2, 3, 4` drafts per cycle) for Dory-2.0-4B (`per_loop` KV + exact GDP/conv state snapshot & prefix rollback to the accepted token count!) combining:
   - **Arm A1:** `HalfShift-Pointer` (exact 0-cost suffix/pointer drafter) + **batched parallel `M=K+1` verification** + exact rollback,
   - **Arm A2:** Dory's native `loop_draft` (or `HalfShift-Pointer` fallback + native `k=2` draft when pointer misses!) + **batched parallel `M=K+1` verification** + exact rollback,
   - **Control:** fused sequential `k=4, M=1` (`54.33–57.58 tok/s`).
2. **Kill Gate A (Strict):**
   - **`0/192` greedy mismatches** on ALL 4 fixed 48-token prompts (repeat + diverse prompts, matching deterministic `k=4, M=1` bit-for-bit on token IDs!) — fixing Stage-1B's `41/192` bug PERMANENTLY!
   - **Real wall-clock RTX 3080 speedup** strictly beating `control` decode `tok/s` (and beating Stage-1B `57.58 tok/s` if possible on the fused W4A16 weights!), peak VRAM `<= 4.5 GiB`, real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + temperature + thermal disclaimer!
   - Test BOTH repetitive/code prompts AND non-repetitive WikiText-2 / reasoning prompts so we report BOTH regimes honestly (no cherry-picking!).

### Strike B — Activation-Aware Compact Quantization (`<= 2.85 GiB`, Beating Stage-1B `6.7952` WT2 PPL, `0` `A3` Causal Leakage!)
1. Starting from cached BF16 (`nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`), keep **`embed_tokens` & `lm_head` in BF16** (or test W8 per-channel on `lm_head` if needed for `< 2.85 GiB`) and keep ONLY **`A_log`, `dt_bias`, `beta`, norms, conv1d** in FP32/BF16 (`< 10 MiB`!).
2. Run a disciplined **3-arm quantization ablation** on the linear projection layers (calibrated on a small 64-sequence calibration slice of C4/random-seed text — **strictly disjoint from the WikiText-2 eval windows!**):
   - **Q1 (Baseline W4A16 g128):** Stage-1B parity control (`2.874 GiB`, `6.7952` WT2-256 PPL).
   - **Q2 (Activation-Aware AWQ-Scaled Asymmetric W4A16 g64/g128, NO `relu^2` FWHT smearing):** compute per-input-channel activation RMS scale $s_j = \mathrm{RMS}(x_j)^\alpha$ ($\alpha \in \{0.5, 0.75\}$) from calibration activations (strictly respecting `relu^2` sparsity on `W_down`!), apply exact scale absorption `W_scaled = W * diag(s)` before asymmetric `W4A16` group quantization (`g=64` on attention/GDP projections + `g=128` on MLP), preserving exact-zero sparsity!
   - **Q3 (Mixed-Precision Loop-Aware `G1` — BF16/W8 on the `4.01%` shared loop core + AWQ-W4A16 on outer layers):** remember Dory's middle loop parameters are ONLY `165M` (`4.01%` of weights!) yet run **4× per token** (so their quantization error compounds `4×`!). Keeping that `4.01%` loop core at **W8A16** (`+0.08 GiB` only!!) while quantizing outer layers with AWQ-W4A16 (`g=128`) directly targets the 4× error-compounding bottleneck!
3. Add **row-wise dynamic `A3` causal activation quantization** (per-token dynamic scale `s_t = max(|x_t|)/127` in W8, NOT clipped `[-1, 1]` Q1.15!) as an optional causal-quant runtime mode and verify **`0` changed prefix logits** on suffix mutations (`16 / 256 / 1024`) AND measure its exact WT2 PPL delta!
4. **Kill Gate B (Strict):**
   - Total serialized weight payload **`<= 2.95 GiB`** (beating official `3.278 GiB` NVFP4!).
   - **WT2 PPL at 256 / 512 / 1024 tokens STRICTLY beating Stage-1B (`< 6.7952` / `< 6.2828` / `< 8.2949`)** AND beating or matching Stage-1B on 4 real-task prompts!
   - **`A3` dynamic-row causal leakage `== 0`**!
   - **If and ONLY if Strike A & Strike B BOTH PASS:** stage the winning checkpoint cleanly in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/` (including `model.safetensors`, `config.json`, `modeling_dory2.py`, `crystalspec_v7.py`, `SHA256SUMS`, `LICENSE` OpenMDW-1.1 copied from Stage-1B — ZERO HF upload yet, ZERO weights inside `expedition/`!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/dory2_v7_stage2b/`)
1. Clean modular Python code + standalone CPU exact verifier `verify_stage2b_exact.py` (`3x -I -B`, `-I -O -B`, `-I -B -W error` byte-identical!).
2. `STAGE2B_VERDICT.json` (all exact tok/s, PPL 256/512/1024, payload GiB, peak VRAM GiB, NVML telemetry, SHA-256s, explicit PASS/KILL per arm).
3. Staged checkpoint in `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v7/` (ONLY if Kill Gates A & B pass; verify `WEIGHTS=0` in `expedition/`).
4. Concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/DORY2_V7_STAGE2B_RECEIPT.md`.
