# Door 23 — `ShtukaLogDetSU2` Stage-2 Real-Text LM, MQAR & Trap-5 Wall-Clock GPU Benchmark (CPU Prep + Preregistration)

**Context & Ground Truth (DO NOT RE-RUN DOOR 8B GPU):**
Door 8B (`ShtukaLogDetSU2`) ALREADY PASSED **5/5** preregistered Stage-1 kill gates on our live `NVIDIA GeForce RTX 3080 Laptop GPU` (`torch 2.15.0+cu132`, `69.80s`, `35.04 W` NVML):
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/gpu/STAGE1_VERDICT.json`
- Source implementation: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/shtuka_logdet_su2_layer.py`
- Verified Stage-1 wins: `9.97e-7` Gram drift at `L=1024` (`>3.89e6x` tighter than matched control), `2.00e-7` `O(d)` / `2.33e-6` `SL(d)` equivariance, `8.09x-8.32x` real RTX 3080 CUDA-event & wall-clock speedup (`36.18x` modeled op reduction), `576/576` (`100.00%`) `S_4` length extrapolation (`L_train=16 -> L=256,1024`) vs `15-29/576` controls, `9/9` zero-shock online births + `trap5_supported=true` (Differential-LR beat Naive Freeze `3/3` and Single Cosine `3/3`).

**STRICT RULES FOR THIS PREP WORKER:**
1. **ZERO GPU EXECUTION (`CUDA_VISIBLE_DEVICES=""` is set).** Do NOT run CUDA, PyTorch GPU, or Lean `lake build` in this job. Everything you run must execute cleanly on CPU (`--device cpu --smoke`) and prepare a tamper-evident, SHA-256-sealed GPU harness ready to fire immediately on our RTX 3080 Laptop GPU (`8 GiB` VRAM).
2. **NO-CLAUDE-ON-ML (`H4`)** — you are `gpt-6.3-astra`. Keep code/prose 100% pure engineering & math.
3. **Device allowlist:** Accept `("NVIDIA GeForce RTX 3080", "GeForce RTX 3080", "NVIDIA GeForce RTX 3080 Laptop GPU")` (do NOT hardcode desktop-only!).
4. **Offline only (`HF_HUB_OFFLINE=1`):** Inspect local offline text corpora under `[REDACTED_SECRET:unix_home_path]/hf-datasets`, `[REDACTED_SECRET:unix_home_path]/Projects`, and `[REDACTED_SECRET:unix_home_path]/.cache` (read-only search, bounded) to select a genuine, clean, license-safe real-text language modeling dataset (e.g., TinyStories / WikiText-2 / byte-level or BPE local corpus). Record its exact file path and SHA-256 in the preregistration. If multiple exist, prefer WikiText-2 or TinyStories (or standard English prose with train/val/test splits cleanly separated by document/hash so zero leakage occurs).
5. **Honest falsifiability (Laws 2, 3, 4, 5):** Never rig thresholds, never hide where RoPE Transformers beat pure `ShtukaLogDetSU2`, and include a **hybrid arm** (`ShtukaLogDetSU2 + Local Sliding-Window Attention`) alongside pure `ShtukaLogDetSU2` so we discover honestly whether pure SU(2)+LogDet suffices or whether the winning real-text architecture is a Shtuka+Local hybrid!

## Mission — Design, Seal & CPU-Verify Door 23 Stage-2 Benchmark

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door23_shtuka_stage2_real_lm_mqar/`

### Part 1: Architecture & Compute-Multiplier Engineering
Inspect `door8b_shtuka_reversible_gpu/shtuka_logdet_su2_layer.py` and build `shtuka_stage2_models.py` implementing **5 strictly parameter-matched causal sequence architectures** (exact parameter table + forward FLOP audit printed to receipt):
1. **`ShtukaLogDetSU2_Pure`**: Exact closed-form parallel associative scan over `2x2` `SU(2)` / unit-quaternion blocks (eliminating Python token loops via vectorized Blelloch/Hillis-Steele parallel prefix scan in PyTorch!) + exact LogDet (`H* = A^{-1}`) positive-definite Gram calibration + exact zero-shock head-birth API (`birth_heads(...)` preserving `|ΔL_0| < 1e-5` on step 0 with one-way active incoming projections and zero outgoing projections).
2. **`ShtukaLogDetSU2_Hybrid`**: Same parallel-scan `ShtukaLogDetSU2` global transport core + lightweight causal local sliding-window attention (`w=32` or `w=64`) to test the Law-5 "structured global transport + local associative sharpening" braid!
3. **`Control_RoPE_Transformer`**: Standard causal Transformer (RoPE + RMSNorm + SwiGLU, matched parameter count within `<=1.5%`).
4. **`Control_DiagLinearSSM`**: Matched causal diagonal gated linear recurrence / GLA-style state-space model (exact parallel scan, NO `SU(2)` non-Abelian rotation and NO LogDet gauge calibration).
5. **`Control_UncalibratedSU2`**: Identical to `ShtukaLogDetSU2_Pure` with LogDet `H*=A^{-1}` calibration ablated off (directly isolates the contribution of LogDet calibration).

Also verify in `verify_door23_exact.py` (exact rational/float algebraic oracle, R4 3/3 parity across `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s):
- Exact equivalence of parallel Blelloch/Hillis-Steele `SU(2)` associative scan vs sequential scan (`max_abs_err < 1e-5` across `L = 16, 64, 256, 1024`).
- Exact unitarity / Gram preservation of `SU(2)` parallel scan (`||Q^T Q - I|| < 1e-5`).
- Exact zero-shock head birth (`max_abs_logit_diff < 1e-5`) and non-zero step-1 incoming gradient on newly born heads (`> 0`).
- Exact causal masking check (perturbing token `t+1` causes `0.0` change at positions `<= t` across ALL 5 models).

### Part 2: Preregistered Stage-2 GPU Suite (`PREREG_DOOR23_STAGE2.md` + `run_door23_gpu_bench.py`)
Design 3 real-world GPU tasks that fit cleanly inside `< 600s` total wall time and `< 4 GiB` peak VRAM on RTX 3080 Laptop GPU (8 GiB VRAM), with full NVML (`nvidia-smi` polling) telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_allocated_bytes`, `exit_allocated_bytes == 0`):
- **Task A — Real-Text Causal Language Modeling & Length Extrapolation:** Train all 5 parameter-matched models at `L_train = 128` on the verified local offline text corpus (3 held-out seeds), evaluate held-out validation `bpb` (bits per byte) at `L = 128`, zero-shot length extrapolation at `L = 512` and `L = 1024`, W8A8 symmetric per-channel quantization `Δbpb`, plus real RTX 3080 `tok/s` and `tok/J` at `L = 128, 512, 1024, 2048`.
- **Task B — Multi-Query Associative Recall (`MQAR`) + Non-Abelian Stress:** Held-out key-value retrieval across `L = 128, 512, 1024` (with strictly matched training budget and random-label / scrambled-input quotient nulls) comparing all 5 arms.
- **Task C — Equal-Wall-Clock Guided Capacity Expansion on Real Text (Trap-5 Cure on LM!):** Compare (1) Compact -> Expanded `ShtukaLogDetSU2` with **Differential-LR** (`lr_new = lr_peak`, `lr_old = 0.35 * lr_peak`, zero-shock birth at 40% wall time), (2) Naive Freeze, (3) Single Decaying Cosine, and (4) Full-Size From-Scratch baseline — ALL under **identical wall-clock budget** on real text (3 seeds), measuring final validation `bpb`, zero-shock `|ΔL_0|`, and step count advantage!

Define explicit, harsh, falsifiable preregistered kill gates **`KG-1..KG-5`** in `PREREG_DOOR23_STAGE2.md`:
- `KG-1`: Causal zero-leakage (`0.0`), parallel-vs-sequential scan parity (`<1e-5`), unitarity (`<1e-5`), and zero-shock birth (`|ΔL_0| < 1e-5`) across all seeds.
- `KG-2`: Real RTX 3080 GPU throughput (`tok/s`) AND energy efficiency (`tok/J`) at `L = 1024, 2048`: `ShtukaLogDetSU2_Pure` and/or `ShtukaLogDetSU2_Hybrid` achieves `>= 2.0x` real wall-clock `tok/s` and `>= 1.8x` `tok/J` vs parameter-matched `Control_RoPE_Transformer` (while staying `< 4 GiB` peak VRAM).
- `KG-3`: Real-text quality & length extrapolation: best Shtuka arm beats `Control_DiagLinearSSM` and `Control_UncalibratedSU2` on held-out `L=512/1024` extrapolation `bpb` (and reports exact delta vs `Control_RoPE_Transformer` honestly — no spin!).
- `KG-4`: `MQAR` held-out accuracy at `L=512/1024`: best Shtuka arm beats `Control_DiagLinearSSM` and `Control_UncalibratedSU2` and exceeds matched null by a wide margin.
- `KG-5`: Real-text Trap-5 wall-clock growth: Differential-LR growth achieves zero-shock (`|ΔL_0| < 1e-5`), beats Naive Freeze and Single Cosine in `3/3` seeds on held-out real-text `bpb`, and reports exact delta vs equal-wall-clock Full-Size From-Scratch honestly!

### Part 3: CPU Verification, Sealing & Report
1. Run `verify_door23_exact.py` under R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical receipts).
2. Run unit tests (`test_door23.py`) including exact causal checks, parameter parity, zero-shock births, and parallel-scan equivalence.
3. Run `run_door23_gpu_bench.py --device cpu --smoke` to produce `STAGE1_VERDICT.json` (`verdict: "CPU_SMOKE_ONLY"`, `stage2_pass: false`) and confirm clean atomic receipt writing and deterministic replay.
4. Seal `PREREG_SHA256SUMS` and `SHA256SUMS` and verify `sha256sum -c PREREG_SHA256SUMS && sha256sum -c SHA256SUMS`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door23_shtuka_stage2_real_lm_mqar/DOOR23_STAGE2_PREP_AND_CPU_SMOKE_REPORT.md` with:
   - Exact selected offline dataset path + SHA-256 + train/val split proof
   - Exact 5-arm parameter & modeled FLOP table
   - Exact R4 3/3 & CPU smoke numbers
   - Exact copy-paste `host_resource_guard.py` command to execute `--device cuda` on our RTX 3080 Laptop GPU.
