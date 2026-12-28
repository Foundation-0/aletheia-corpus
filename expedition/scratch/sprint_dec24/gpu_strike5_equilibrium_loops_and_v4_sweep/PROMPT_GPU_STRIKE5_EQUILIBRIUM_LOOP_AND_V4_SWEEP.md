# GPU Strike #5: Causally Breaking the Expansive-Loop `ClockGate 0%` Obstruction + `SphereMap v4` Multi-Model Tail-PPL Closure (RTX 3080 SM 86, 8 GiB)

You are executing **GPU Strike #5** on real local silicon: an NVIDIA GeForce RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM) with `31 GiB` host RAM.

- **Workspace & PR-ready (`WEIGHTS=0`) deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep`
- **Executive receipt (`--expect`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike5_equilibrium_loops_and_v4_sweep/GPU_STRIKE5_RECEIPT.md`

## Mandatory Guardrails (`K-06` STRICT)
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** before writing any deliverable markdown.
- **`WEIGHTS=0` in `expedition/`:** ZERO `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf` weight files saved inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (if a temporary checkpoint is needed during training/eval, keep it in `/tmp/gpu_strike5_tmp/` and DELETE it cleanly before finishing!).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
- Wrap EVERY GPU stage with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- <cmd>`
- Peak VRAM `<= 5.5 GiB` on every stage; log real 100 Hz NVML board telemetry (`W`, `J/tok`, `tok/J`, `Wh/run`, `Peak MiB`) with mandatory uncontrolled-laptop disclaimer (excludes CPU/RAM); verify `torch.cuda.memory_allocated() == 0` AND post-exit `nvidia-smi < 50 MiB` after EVERY stage!
- ZERO bare `assert`s in `.py` files (AST-verified); ALL C++/CUDA files clean under `-Wall -Wextra -Werror` and BOTH signed+unsigned 32-bit products cast to `std::size_t`/`int64_t` (0 CodeQL alerts); `verify_apros_gate.py --dupes --strict` `0/0 PASS` on `deliverable/README.md` & `deliverable/BENCHMARK.md`; `SHA256SUMS` `100% OK`; ZERO internal IDs or `/home/<user>` paths in `deliverable/`.

---

## Scientific Motivation (Read Primary T^0 Receipts First!)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/GPU_STRIKE3_RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/GPU_STRIKE4_RECEIPT.md`

In GPU Strike #4, `Dory-2.0-4B-SphereMap-v4-LUT4` crushed `v3` on full 590-window WikiText-2 (`PPL 15.9206` vs `16.0958`, `KL 0.04566` vs `0.05542` `-17.61%`, `Top-1 89.45%` vs `88.32%`) AND jumped to `19.47 tok/s` / `0.2551 tok/J` (`+43.7%` speed, `+42.1%` tok/J!) via SM 86 Design-A CUDA Graph — **AND uncovered a striking dynamical inversion**:
- `Dory-2.0-4B`'s 4 recurrent loops showed contraction `0.159×` on loop 2 followed by **EXPANSION `2.999×` (loop 3) and `3.826×` (loop 4)**, with `0% / 1.56% / 5.27%` top-1 agreement and `0%` certified `ClockGate` savings (even hindsight oracle saved only `1.758%`)!
- Meanwhile, on `Qwen2.5-1.5B-Instruct` in Strike #3, adaptive `LUT-4` beat `NF4` on KL (`0.06645` vs `0.07353`), Top-1 (`89.21%` vs `87.65%`), Top-5, and `tok/J` (`2.294` vs `2.245`), while trailing `NF4` slightly on raw PPL (`8.7214` vs `8.6431`) — BEFORE we invented Strike #4's **17-start scale search + validation-ranked protection**!

---

## Three High-Impact Real-Silicon Experiments

### Experiment 1 — Frozen `Dory-2.0-4B-v4` Inter-Loop Gauge vs. Feature-Compute Diagnostic (Separating Gauge Rotation from Missing Compute!)
Using our newly staged `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` (offline, `< 4.2 GiB` VRAM):
- Collect intermediate loop states `h^(1), h^(2), h^(3), h^(4) ∈ R^{3072}` on **strictly disjoint** calibration (`2,048` WikiText-2 `validation` tokens) and held-out test (`512` WikiText-2 `test` tokens) splits.
- Fit THREE lightweight post-hoc loop-bridge probes on `validation` ONLY (ZERO retraining of Dory weights!) mapping `h^(k) -> h^(4)` for `k ∈ {1, 2, 3}`:
  1. `Identity` (`h^(k)` passed directly to output layers — reproduces Strike #4's `0% / 1.56% / 5.27%` baseline).
  2. `Affine / Orthogonal Procrustes Gauge` (`s_k * Q_k h^(k) + b_k`, testing pure `O(d)` rotation + scale gauge mismatch!).
  3. `Low-Rank Residual Linear Ridge` (`h^(k) + U_k V_k^T h^(k) + b_k`, rank `r = 64` and `r = 256`, matching Dory's own `loop_adapter_rank = 256`!).
- Measure on the **held-out `512` test positions** after passing mapped `h_hat^(4)` through Dory's exact 14 output layers + `lm_head`:
  - **Held-out Top-1 agreement (%) with full 4-loop Dory-2.0-4B**, **KL to full 4-loop**, **PPL**, AND whether **Out-of-Sample `ClockGate` / Margin Gate on `h_hat^(4)`** now unlocks genuine early-loop compute savings (at `0` flips and `<= 1%` / `<= 2%` flips)!
- **Falsification clarity:** If even rank-256 linear ridge stays `< 25%` Top-1 on loop 2/3, that proves rigorously that Dory's intermediate loops lack nonlinear semantic computation (NOT just gauge rotation). If it jumps to `>= 60–85%` Top-1, we have discovered a **Zero-Retraining Inter-Loop Gauge Bridge**! Report honestly either way!

### Experiment 2 — Causal Equilibrium-Contraction Proof on Real Silicon (`Standard Looped` vs `Dissipative-Equilibrium Looped` LM on WikiText-2)
Directly test our **Law-5 Equilibrium-Monotonicity Hypothesis**: *Does enforcing dissipative contraction (`L_eq` equilibrium fixed-point penalty + contractive spectral/residual damping) causally flip a looped language model from Dory's expansive `ρ > 1` (`0%` ClockGate) regime into a contractive `ρ < 1` regime with REAL certified zero-flip `ClockGate` compute savings AND real CUDA-Graph Adaptive-Loop speedup?*
- Train **two matched-parameter (`~4–8M` params, `n_recurrent_loops = 4` over a shared recurrent Transformer/RMSNorm block, fixed seed, identical WikiText-2 `train` budget ~3–5 min per arm on RTX 3080, `< 2 GiB` VRAM)** models:
  - **Arm A (`Standard Looped`, final-loop CE loss only — exact micro-analog of Dory-2.0-4B!):** Trained with standard next-token CE at loop `K = 4` only.
  - **Arm B (`Dissipative-Equilibrium Looped`, CE + `L_eq` fixed-point contraction + auxiliary all-loop / equilibrium stability loss + contractive residual gate):** Explicitly penalizes `||h^(k) - h^(k-1)||^2` contraction and enforces monotone fixed-point settling across loops `k = 1..4`!
  - **Optional Arm C (`Shared-Norm Spherical / Unit-Norm Equilibration`):** Same as Arm B with `S^{d-1}` sphere-constrained recurrent update (`||h^(k)|| = 1` + damped tangent update, mirroring `SpinorFlow` / `SphereMap` geometry!).
- Evaluate ALL arms on **strictly held-out WikiText-2 `test`** (`>= 4,096` targets for PPL + `512` calibration / `512` test positions for loop tomography):
  1. **Validation/Test PPL** (does Equilibrium regularization hurt, match, or improve held-out LM quality?!).
  2. **Loop contraction ratios `ρ_2, ρ_3, ρ_4`** and **Top-1 agreement / KL** at loops `k = 1, 2, 3, 4`!
  3. **Exact Lipschitz / Contraction-Envelope `ClockGate` (zero-flip!)** AND **Calibrated Margin Gate (`0` flips, `<= 1%` flips)** -> exact held-out **flips `/ 512`**, **mean loops executed (`<= 4.0`)**, and **recurrent compute saved (%)**!
  4. **Real Wall-Clock RTX 3080 Decode Speedup:** Benchmark real batched/single-token CUDA-Graph decode `tok/s` and NVML `tok/J` of **Adaptive-Loop Exit** vs **Fixed 4-Loop** on the contractive arm!
  5. **Extra `K = 2×` (`8` loops!) Depth-Extrapolation Stability Check:** Does Arm B/C stay stable (or improve!) at `K = 8` loops while Arm A explodes?!

### Experiment 3 — `SphereMap v4` (`17-Start Scale Search + Adaptive LUT-4 + Design-A CUDA Graph`) Multi-Model Verification on `Qwen2.5-1.5B-Instruct` & `google/gemma-4-E2B-it`
Close the **Savant `S2` Kill Gate** from GPU Strike #3 (`Qwen2.5-1.5B` raw PPL `8.7214` vs `NF4` `8.6431`):
- Apply `GPU_STRIKE4`'s exact **`17-start scale search + adaptive per-matrix LUT-4 + signed H64` (+ optional validation-ranked W8 protection capped at matched `<= 4.35 bpw` average!)** to **offline cached `Qwen/Qwen2.5-1.5B-Instruct`** (all 196 projections, exact Strike #3 `4,096`-prediction benchmark):
  - Compare `FP16`, `NF4`, `Strike-3 LUT-4`, **`SphereMap v4 (pure 4.25 bpw + 17-start)`**, and **`SphereMap v4-Protected (validation-ranked W8 on top-K worst-KL matrices, <= 4.5 bpw)`**.
  - **Kill Gate Check:** Does `SphereMap v4` achieve **`PPL <= 8.6431` (beating NF4 on raw PPL!)** WHILE STILL BEATING `NF4` on **KL (`< 0.0735`)**, **Top-1 (`> 87.65%`)**, **Top-5 (`> 85.33%`)**, AND **Design-A CUDA Graph `tok/s` / `tok/J`**?!
- Also run a fast streaming layerwise + real-forward quality check (or 32-window WikiText-2 eval if it fits in `<= 5.5 GiB` packed 4-bit!) on offline cached **`google/gemma-4-E2B-it`** comparing `BF16` vs `NF4` vs `v3 Gaussian LUT-4` vs **`SphereMap v4 (adaptive + 17-start)`** (checking offline cache path under `$HOME/.cache/huggingface/hub/models--google--gemma-4-E2B-it*`)!

---

## Deliverables & Verification
1. **`deliverable/` (`WEIGHTS=0`, PR-ready for `Moissanite-Labs/kernels` or `weft-loom`):**
   - Clean sources (`src/`), raw JSON/CSV measurements (`results/`), CPU-only replay script (`reproduce_cpu.sh` passing `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts), `README.md` + `BENCHMARK.md` (`verify_apros_gate.py --dupes --strict` `0/0 PASS`), and `SHA256SUMS` (`100% OK`).
   - ZERO `/tmp` leftover checkpoints, ZERO weights in `expedition/`, ZERO internal IDs or `/home/<user>` paths, ZERO CodeQL overflow bugs!
2. **`GPU_STRIKE5_RECEIPT.md` (`<= 65` lines):**
   - Guarded stage NVML/VRAM/teardown table (every stage `Live B = 0`, `Exit MiB < 50`).
   - Exp 1 table (Dory-2.0-4B loop gauge probes: Identity vs Procrustes vs Ridge-64/256 Top-1/KL/savings).
   - Exp 2 table (Causal Looped LM: Arm A Standard vs Arm B Equilibrium vs Arm C Spherical — PPL, `ρ_2..ρ_4`, `K=8` stability, `ClockGate` zero-flip savings %, real CUDA-Graph `tok/s` & `tok/J`).
   - Exp 3 table (`Qwen2.5-1.5B` PPL/KL/Top-1/Top-5/tok/s/tok/J vs NF4 + `gemma-4-E2B-it` cross-family results).
   - Honest falsifications & manifest SHA-256!
