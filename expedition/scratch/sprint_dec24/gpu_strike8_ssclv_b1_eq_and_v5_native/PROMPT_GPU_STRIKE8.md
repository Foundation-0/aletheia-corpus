# GPU Strike 8 (RTX 3080 Laptop, SM 86, 8 GiB): Lossless Self-Speculative Loop Verification on Dory-2.0-4B, Batch-1 Static Two-Graph Equilibrium Pareto Breakthrough, and Flagship `SphereMap v5` Native Validation

You are executing a rigorous, hypothesis-driven real-silicon RTX 3080 (`SM 86`, 8 GiB VRAM) research strike building directly on the exact mechanisms isolated in `scratch/sprint_dec24/gpu_strike7_v5_flagships_dory_state_and_pareto_eq/GPU_STRIKE7_RECEIPT.md`.

## Non-Negotiable Hardware, Safety & Local-Only Constraints
- **ZERO UPLOADS:** Do NOT upload anything to Hugging Face or GitHub, and do NOT modify any existing folders under `~/hf-releases/` or `~/.cache/huggingface/hub/` (read-only inputs only!).
- **Single-Slot Host Guard (`K-06`):** EVERY GPU stage MUST run inside:
  `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- <cmd>`
- **VRAM Cap:** Keep peak sampled board VRAM strictly `<= 5.8 GiB` (`<= 5.5 GiB` preferred for both flagships).
- **Real NVML Telemetry + Teardown:** Every GPU stage MUST log real 100 Hz NVML board power (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) with the honest **uncontrolled laptop board-only disclaimer**, AND explicitly assert/verify `torch.cuda.memory_allocated() == 0` and post-exit `nvidia-smi < 50 MiB` (`2 MiB`). Do NOT use experimental `cuGraphInstantiateWithFlags` conditional nodes that crash on SM 86!
- **WEIGHTS = 0 in `deliverable/`:** Keep any temporary checkpoints/logits strictly outside `deliverable/` (e.g., in `temporary/`, deleted or excluded from `deliverable/`). `deliverable/` MUST contain zero `.safetensors`/`.bin`/`.pt`/`.gguf`, zero ELF binaries, zero `__pycache__`/`.pyc`, zero `/home/` paths, zero internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`, `ALETHEIA_*`), zero agent/vendor names, zero em dashes (`—`).
- **Code Quality:** `0` bare `assert`s in `.py` (AST-verified); explicit casts in `.cu` compiling cleanly with `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c`; CPU-only replay script (`reproduce_cpu.sh`) passing identically in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`); BOTH `deliverable/README.md` and `deliverable/RESULTS.md` passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0 failure(s), 0 warning(s)` — read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!).

---

## Experiment 1 — Lossless Self-Speculative Chunked Loop Verification (`SSCLV`) on `Dory-2.0-4B`
### Scientific Diagnosis (from `GPU_STRIKE7`)
Single-token early exit failed live decode (`170/384`) NOT because Pass-3 predictions were bad (`380/384` replay, `496/512 = 96.9%` independent-history text match, `KL = 0.01987` nats!), but because a single rare Pass-4 Conv1D + DeltaNet state perturbation compounds into greedy prefix divergence. Meanwhile, single-token decode is 100% memory-bandwidth bound (`19.4 tok/s`).

### Mechanism to Build & Benchmark
Implement **Self-Speculative Chunked Loop Verification (`SSCLV`)** on `Dory-2.0-4B` (using the local packed `dory-2.0-4b-spheremap-v4-lut4` or BF16/quantized engine cleanly under `<= 5.5 GiB` VRAM — match the exact `GPU_STRIKE7` `fixed-4` baseline so the comparison is 100% apples-to-apples!):
1. **Draft Phase (`γ ∈ {3, 4, 6, 8}` tokens):** Draft `γ` tokens sequentially using shallow passes (`Pass 1..3 + Rank-256 readout bridge` with `p3->p4` transfer state, AND test `Pass 1..2 + readout bridge` if acceptance rate is high enough!), snapshotting the exact pre-draft Conv1D ring, DeltaNet recurrent state, and Attention KV cache lengths!
2. **Batched Verification Phase (SINGLE weight read of Pass 4, or Pass 3+4, over all `γ` drafted tokens + 1 bonus position!):**
   - Run the full model's exact missing pass(es) in parallel/chunked form over the drafted `γ` tokens (replaying the exact recurrent Conv1D + DeltaNet step-by-step from the clean pre-draft state, reusing the already-computed Pass 1..3 hidden states or verifying cleanly!), find the first mismatch position `j`, accept ALL `j` exact-match tokens PLUS the exact corrected token at `j` (or bonus token if `j = γ`), and commit the **EXACT Pass-4 Conv1D ring, DeltaNet state, and KV cache** up to `j+1` (zero state drift, mathematically **100% lossless greedy equivalence**!).
3. **Strict Controls & Measurements (same 3 live prompts × 128 generated tokens = `384` tokens, median of 3 timed runs + 100 Hz NVML):**
   - `fixed-4` reference (`384/384`, exact `tok/s` & `tok/J`).
   - `SSCLV-P3` (`γ ∈ {4, 6, 8}`, reporting exact match `?/384`, mean accepted tokens per verify cycle, acceptance rate, real wall-clock `tok/s`, `tok/J`, speedup ratio).
   - `SSCLV-P2` (if `P2` readout bridge trained/calibrated cheaply on `<= 2,048` tokens achieves `>= 70%` acceptance — test honestly whether `P2` or `P3` wins real wall-clock speed!).
   - **Honest Ablation / Failure Diagnosis:** Report exact breakdown of draft time vs batched-verify time vs state-rollback overhead so we know exact roofline limits on SM 86!
   - **Gate 1 Pass Target:** **`384/384` (100.0% EXACT bit-for-bit greedy match!)** AND strictly faster real wall-clock `tok/s` (`>= 1.12×` over `fixed-4`) AND `tok/J` (`>= 1.10×`). If overhead eats the speedup, report honestly as `FAIL` with exact ms-per-phase breakdown!

---

## Experiment 2 — Breaking the `>= 1.25×` Single-Stream (`Batch = 1`) Barrier on Pareto-Dominating Equilibrium Looped LMs (`SM 86` Static Two-Graph + C++/CUDA Dispatcher)
### Scientific Diagnosis (from `GPU_STRIKE7`)
Across all 3 seeds (`11, 22, 33`), our Equilibrium Looped LM solved **`1,024/1,024` hard multi-hop cases** vs **`52, 53, 47 / 1,024`** for matched fixed-`K=2` shallow controls, exited every easy case at `K=2` and ran every hard case at `K=4` (`0/6,144` flips), and hit **`1.313–1.319×` real `tok/s` & `1.313–1.322×` `tok/J`** at fused batch `2,048`, while single-stream `batch = 1` stopped at `1.210–1.215×` because Python/PyTorch kernel launch overhead ate ~10% of the step time (and experimental conditional CUDA graphs crashed in `cuGraphInstantiateWithFlags`).

### Mechanism to Build & Benchmark
1. **Zero-Crash Static Two-Graph + Pinned-Flag C++ Dispatcher (NO `cuGraphInstantiateWithFlags` conditional nodes!):**
   - Capture two standard, rock-solid static CUDA graphs (`graph_p12`: passes 1–2 + scalar contraction norm written into a 4-byte pinned host flag via `cudaMemcpyAsync`; `graph_p34`: passes 3–4 reading the exact same GPU state buffer + readout head), driven by a tiny strict C++/CUDA loop (`-Wall -Wextra -Werror -Wconversion`) OR zero-allocation PyTorch `CUDAGraph.replay()` with pre-allocated pinned tensor — eliminating per-pass Python dispatch!
   - Benchmark across **ALL 3 matched seeds (`11, 22, 33`)** at **`batch = 1`** (single-stream!) AND `batch = 64` AND `batch = 2,048`, comparing against matched static-CUDA-graph `fixed-K=4` baseline (100% fair: baseline ALSO uses static CUDA graph!) and matched `fixed-K=2` shallow control!
   - **Gate 2A Pass Target (`Batch = 1` Single-Stream):** Across ALL 3 seeds, **`0/6,144` flips**, `1,024/1,024` hard accuracy vs shallow control, **`>= 1.25×` real wall-clock `tok/s`** AND **`>= 1.25×` real `tok/J`** AT **`BATCH = 1`** vs static-graph `fixed-K=4`!
2. **Bonus Real-Language Generalization Check (WikiText-2 Mixed-Confidence Adaptive-Depth Equilibrium LM, 3 seeds or matched seed pair if within time budget):**
   - Train/evaluate a compact Equilibrium Looped LM (`Arm B`) vs standard looped (`Arm A`) vs matched fixed-`K=2` shallow control on **real WikiText-2 tokens** (using the same static two-graph batch-1 runtime!) to test simultaneously: (i) `K=4 -> K=8` depth-stability advantage on real language, (ii) whether adaptive exit on real text beats `fixed-K=2` on WikiText-2 PPL while beating `fixed-K=4` on real `batch = 1` `tok/s` & `tok/J`!

---

## Experiment 3 — `SphereMap v5` Flagship Native Validation (`Nemotron-3.5-Decision-8B` Native Bidirectional Task + `Dory-2.0-4B` Release-Layout `v5` Fusion Check)
### Scientific Diagnosis (from `GPU_STRIKE7`)
On `Nemotron-3.5-Decision-8B`, `SphereMap v5` (`α=0.75`) already set our all-time best causal KL (**`0.03243`** vs v3 `0.04042` & NF4 `0.03846`, just 1 Top-1 match behind NF4), and on `Dory-2.0-4B`, release-layout `v5` (4,096-tok calibration + 10% RMS floor) slashed KL to **`0.06278`** (`88.13%` Top-1, `19.500 tok/s`). Two targeted checks make the flagship release decision 100% airtight:
1. **`Nemotron-3.5-Decision-8B` Native Bidirectional Decision Evaluation + 4,096-Token `v5` Calibration:**
   - Upgrade Nemotron `v5` calibration to the same 4,096-token + 10%-mean RMS floor that unlocked Dory, sweep `α ∈ {0.25, 0.50, 0.75}` on validation, and evaluate on:
     (a) Fresh held-out causal WikiText-2 slice (`offset 65,536`, 1,024+ targets: KL, Top-1, Top-5, raw & calibrated PPL, strict window wins vs `v3` & `NF4`, plus fused `tok/s` & `tok/J`);
     (b) **Native bidirectional decision-ranking / classification probe** (using Nemotron-3.5-Decision-8B's actual bidirectional attention forward pass on a held-out set of >= 128 structured decision pairs/prompts, measuring exact teacher-vs-quantized decision agreement, score MSE/MAE, Spearman/Pearson correlation, and KL vs `v3` and `NF4`!).
2. **`Dory-2.0-4B` Release-Layout `SphereMap v5` Zero-Overhead Fusion Audit:**
   - Confirm on an independent held-out WikiText-2 slice (`offset 98,304`, fresh unseen text!) whether release-layout `v5` (inverse activation scale fused directly into the packed Hadamard sign/scale metadata so runtime performs ZERO extra multiply vs `v4`!) beats BOTH `v4` and `NF4` on KL & Top-1 while matching `v4`'s exact decode speed (`>= 99.5%` of `v4` `tok/s`) and `tok/J`!

---

## Packaging & Output Requirements
- Base directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native`
- Weight-free deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/deliverable/`
  - Contains `README.md`, `RESULTS.md`, `reproduce_cpu.sh`, `src/` (all `.py`/`.cu` sources), `results/` (all raw JSON/CSV/NVML telemetry, 0 weights), and `SHA256SUMS` (100% verified via `sha256sum -c --status SHA256SUMS`).
  - Both `README.md` and `RESULTS.md` MUST pass `verify_apros_gate.py --dupes --strict` (`0 failure(s), 0 warning(s)`).
- Executive receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike8_ssclv_b1_eq_and_v5_native/GPU_STRIKE8_RECEIPT.md` summarizing every gate verdict honestly (`PASS`/`FAIL`), exact raw metrics, NVML telemetry across all stages (confirming peak VRAM `<= 5.8 GiB`, `Live B = 0`, `Exit MiB = 2` on EVERY stage!), `SHA256SUMS` count, and clean-room `apros` + 3-mode CPU replay verification.
- **REMINDER:** ZERO uploads to HF or GitHub. Leave the RTX 3080 completely idle (`< 50 MiB`) on exit.
