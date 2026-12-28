# GPU Strike #4: `Dory-2.0-4B-SphereMap-v4-LUT4` — Real-Silicon Adaptive LUT-4 + SM 86 Design-A CUDA Graph + Recurrent-Loop `ClockGate` (RTX 3080 SM 86, 8 GiB)

You are executing **GPU Strike #4** on real local silicon: an NVIDIA GeForce RTX 3080 Laptop GPU (`SM 86`, 8 GiB VRAM) with `31 GiB` host RAM.

- **Experiment & PR-ready (WEIGHTS=0) workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4`
- **Staged HF release directory (LOCAL ONLY — DO NOT PUSH TO HUGGING FACE!):** `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4`
- **Executive receipt (required `--expect`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/GPU_STRIKE4_RECEIPT.md`

## Mandatory Skills, Hard Rules & Guardrails
1. **Read Skills First:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` (SOP-13 staging layout, metadata, upstream licenses, NVML fields, zero internal IDs) and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory prose gate for READMEs and receipts).
   - **CRITICAL HOLD:** **DO NOT upload, push, or create any remote Hugging Face repo or PR!** Stage locally under `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` ONLY (`HF_HUB_OFFLINE=1` everywhere).
2. **`WEIGHTS=0` in `expedition/`:** ZERO `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, `.gguf` weight files anywhere under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. ALL quantized weights (`model.safetensors`, tokenizer files, release artifacts) live strictly under `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/`.
3. **Host Resource Guard & GPU Teardown (`K-06` STRICT):**
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
   - Wrap EVERY GPU stage (calibration, quantization, WikiText-2 eval, decode bench, loop-ClockGate, reload check) with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N> -- <cmd>`
   - Keep peak VRAM comfortably `<= 5.5 GiB` (ideally `<= 4.2 GiB` for packed 4-bit; stream BF16 tensors layer-by-layer during quantization so peak VRAM stays `< 2 GiB`).
   - Record real 100 Hz NVML board telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `nvml_peak_mib`, `pytorch_peak_mib`) with the mandatory laptop board-power disclaimer (excludes CPU/RAM; uncontrolled laptop thermals).
   - At exit of EVERY GPU stage, explicitly delete tensors, `torch.cuda.synchronize()`, `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`, AND log post-exit `nvidia-smi` (`< 50 MiB`).
4. **Code Hygiene & CodeQL Pre-Check:**
   - ZERO bare `assert` statements in ANY `.py` file (AST-verified!).
   - All `.cu`/`.cuh`/`.cpp`/`.hpp` files MUST cast BOTH signed AND unsigned 32-bit products to `std::size_t` / `int64_t` before indexing or pointer arithmetic (`0` CodeQL `cpp/integer-overflow` or `multiplication-result-converted-to-larger-type` alerts!), compile cleanly with `-Wall -Wextra -Werror`, and pass exact ordered FP32/FP64 unit verification (`0` bit diffs vs reference).
   - All deliverable markdown (`README.md`, `FINDINGS.md`, `GPU_STRIKE4_RECEIPT.md`) MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0 failures, 0 warnings`) with ZERO internal IDs (`GPU_STRIKE*`, `LPI-*`, `SOP-*`, `Track S*`, `AUDIT-*`, `EXP-Q*`, `CS-*`), ZERO `/home/<user>` paths, and ZERO model/vendor/CLI names in deliverable artifacts.

---

## Primary Inputs & Exact Baselines to Beat
Inspect these existing local directories first:
1. **Cached Base Model (`BF16`, offline):**
   `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be/`
   (`Dory2ForCausalLM`: 52 layers = 14 input + 24 recurrent layers executed for `n_recurrent_loops = 4` + 14 output, `hidden_size=3072`, `intermediate_size=12288`, `relu2`, `linear_num_householder=3`, `loop_adapter_rank=256`, `vocab_size=131072`).
2. **Previous Champion Baseline (`v3-lut4`) — EXACT APPLES-TO-APPLES PROTOCOL:**
   `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/`
   Read `FINDINGS.md`, `eval_protocol.json`, `eval_nvml_receipt.json`, `dory_lut4.py`, `modeling_dory2.py`, `configuration_dory2.py`, and `NOTICE_UPSTREAM_LICENSE.txt`.
   - `v3-lut4` (`Gaussian LUT4 + W8 Protected`, 6 down projections in W8, `2,947,072,704 B`, `3,475 MiB` NVML peak):
     - Full 590 WikiText-2 raw test windows (`301,616` targets, `4` loops, `stride=512`, `bos=1`): **`BF16 PPL = 15.5919`** -> **`v3 PPL = 16.0958` (`+0.5039`)**, **`KL = 0.05542 nats/tok`**, **`Top-1 = 88.32%`**.
     - Interleaved decode (`3 x 128` greedy cached tokens after 8 warmup): **`BF16 = 7.99–8.78 tok/s` (`0.134–0.141 tok/J`)**, **`v3 = 13.02–13.89 tok/s` (`0.174–0.181 tok/J`)**.
3. **Also inspect `Dory-2.0-4B-CrystalSpec-v2/`** (`[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-CrystalSpec-v2/`) for recurrent-block sensitivity findings (attention output / recurrent loop protection) and `GPU_STRIKE3` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/src/` & `results/dory2_4b_quant_blueprint.json`), where **Adaptive per-matrix `LUT-4` beat `v3` on `64/65` Dory-2.0-4B matrices (`-11.8%` output error)** AND **SM 86 `Design A` byte-pair packed CUDA kernel + CUDA Graph replay** delivered **`1.55x` real E2E tok/s and `2.05x` real NVML tok/J** on `Qwen2.5-1.5B`!

---

## Three Integrated Experiments + Staged Release

### Experiment 1 — `SphereMap v4` Adaptive Per-Matrix `LUT-4` + Recurrent-Aware Protection (Quality Victory!)
Design and ablate cleanly on the **exact 32-window (`16,384` targets) control split** from `v3`'s `eval_windows.json` / `eval_protocol.json`, then run the **FULL 590-window (`301,616` targets) WikiText-2 raw test evaluation** on the winning `v4` candidate (and matched `v3` + `BF16` references):
- **Core innovation:** Replace `v3`'s rigid global Gaussian 16-level table with **per-matrix (or per-tensor) Adaptive Lloyd-Max `LUT-4`** (16 FP16 centroids fitted directly to each matrix's signed-`H64`-rotated weight distribution, optionally weighted by real forward activation RMS / Hessian diagonal collected from a held-out calibration slice strictly disjoint from WikiText-2 test — NEVER calibrate on WikiText-2 test!! Use WikiText-2 `train` or `validation` ONLY, log exact SHA-256 of calibration token IDs!) + signed `H64` + 3 FP16 least-squares scale refinements.
- **Ablate protection budget (staying `<= 2.95 GiB` `model.safetensors`, ideally `<= 2.75–2.95 GiB`):**
  1. `v4_pure_adaptive`: 100% adaptive per-matrix LUT-4 (no W8).
  2. `v4_protected_6down`: adaptive per-matrix LUT-4 + same 6 worst-KL W8 down projections as `v3` (direct apples-to-apples upgrade over `v3` at identical byte budget!).
  3. `v4_recurrent_protected`: adaptive per-matrix LUT-4 + validation-ranked top-K W8 projections across ALL families (down projections + recurrent-block attention/mixer output projections, capped strictly at `<= 2.95 GB` total file size!). Remember: rank strictly on validation targets, NEVER test!
- **Selection & Falsification Gate:** Compare every candidate head-to-head against `v3-lut4` (`PPL = 16.0958`, `KL = 0.05542`, `Top-1 = 88.32%`) on exact matching targets. Report ALL candidates honestly (including any that lose!). Only promote the winner to the staged `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/` artifact.

### Experiment 2 — SM 86 `Design A` Byte-Pair Packed `LUT-4` CUDA Kernel + CUDA Graph Decode on `Dory-2.0-4B` (Speed & `tok/J` Victory!)
- Adapt our proven `GPU_STRIKE3` **SM 86 `Design A` byte-pair 256-entry `half2` LUT-4 CUDA kernel** (with fused or warp-local signed-`H64` activation rotation so zero extra DRAM round-trips!) to support arbitrary **per-matrix 16-entry FP16 LUT codebooks** cleanly in `Dory2ForCausalLM` (keeping clean CPU/PyTorch fallback for portability!).
- Verify exact numerical parity of the fused SM 86 CUDA kernel (`0` bit diffs vs ordered FP32 reference, relative FP64 error `< 1e-5` across all Dory matrix shapes: `3072x3072`, `3072x12288`, `12288x3072`, `96x3072`, `512x3072`, `256x3072`, etc.).
- Benchmark **interleaved** single-token cached decode (`3 x 128` tokens after 8 warmup, exact `v3` protocol, `4` loops) comparing:
  1. `BF16` (eager + CUDA graph if fits in 8 GiB; else eager)
  2. `v3-lut4` (loaded directly from `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v3-lut4/` under identical live thermal conditions!)
  3. `v4-lut4` eager (SM 86 Design A kernel)
  4. `v4-lut4` **CUDA Graph replay** (SM 86 Design A kernel!)
- Log exact median `tok/s`, `J/tok`, `tok/J`, `Wh/run`, `PyTorch peak MiB`, `NVML peak MiB`, AND per-component decode latency breakdown (projections vs linear-attention/Householder mixer vs attention/KV vs lm_head vs launch overhead).

### Experiment 3 — Real Recurrent-Loop `ClockGate` & Contraction Tomography on `Dory-2.0-4B` (`n_recurrent_loops = 4`)
Directly resolve the `GPU_STRIKE3` `ClockGate 0%` obstruction! `Qwen2.5-1.5B` had no recurrent loops; `Dory-2.0-4B` literally runs **4 recurrent loops over the same 24 shared layers**:
- Collect hidden states `h^(1), h^(2), h^(3), h^(4)` and exit logits `z^(1), z^(2), z^(3), z^(4)` (by passing `h^(k)` directly through the 14 output layers + `lm_head`) on a strict **50/50 out-of-sample split** (`512` calibration positions from WikiText-2 validation/train, `512` held-out test positions from WikiText-2 test!).
- Measure & report:
  1. **Real loop contraction profile:** `||h^(k) - h^(k-1)||_2` and contraction ratio `rho_k = ||h^(k) - h^(k-1)|| / ||h^(k-1) - h^(k-2)||` across loops `k=1..4`.
  2. **Greedy argmax stability across loops:** What % of held-out tokens ALREADY match final loop-4 argmax at loop 1, loop 2, loop 3?
  3. **Strict Zero-Flip Calibrated `ClockGate` vs. Bounded-Drift Adaptive-Loop Gate (`<= 0.5%` and `<= 2.0%` top-1 flip budgets) vs. Entropy/Margin Gate vs. Naive Residual Norm Gate:**
     - Using out-of-sample calibrated loop-contraction / logit-margin / `ClockGate` bounds (`m_k > B_k`), measure exact **held-out flip count `/ 512`**, **KL to 4-loop full model**, **average loops executed (`<= 4.0`)**, and **effective recurrent compute saved (%)**!
  4. **Real Wall-Clock Adaptive-Loop Decode Benchmark (RTX 3080):** If ANY gate achieves `>= 10%` recurrent loop savings at `<= 1%` flip rate (or zero flips!), benchmark real wall-clock `tok/s` and `tok/J` of `v4-lut4 + Adaptive-Loop` vs fixed 4-loop `v4-lut4`! If strict zero-flip certifies `0%` savings even on 4-loop Dory-2.0-4B, report that negative result honestly and diagnose why!

---

## Staged Artifact & Deliverable Verification
1. **Staged Local HF Release (`[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4/`):**
   - Complete drop-in standalone release matching `v3`'s clean structure: `config.json`, `configuration_dory2.py`, `modeling_dory2.py`, `dory_lut4_v4.py` (with embedded or clean CUDA JIT/source + CPU fallback), `model.safetensors`, tokenizer files, `generation_config.json`, `chat_template.jinja`, `LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt`, `quant_manifest.json`, `eval_protocol.json`, `eval_nvml_receipt.json`, `FINDINGS.md`, `README.md` (with proper HF YAML frontmatter, `base_model: nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`, `license_name: openmdw-1.1`), and `SHA256SUMS` (`100% OK`).
   - **Mandatory Cold Reload Verification:** In a separate guarded subprocess, reload the staged directory from disk, verify exact logit/loss parity on `>= 2,048` targets + 128 greedy decode tokens + coherent chat prompt generation, verify `torch.cuda.memory_allocated() == 0` and post-exit `nvidia-smi < 50 MiB`.
   - Run `verify_apros_gate.py --dupes --strict` on staged `README.md` and `FINDINGS.md` (`0/0 PASS`).
2. **PR-Ready (`WEIGHTS=0`) Deliverable (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/deliverable/`):**
   - Include all source code (`src/` CUDA kernels, quantizer, benchmark, loop-ClockGate verifier), JSON/CSV raw measurements (`results/`), clean `README.md` (`apros 0/0`), `reproduce.sh`, and `SHA256SUMS` (`100% OK`), with `WEIGHTS=0`, ZERO bare `assert`s, ZERO CodeQL overflow bugs, ZERO internal IDs or `/home/<user>` paths.
3. **Executive Receipt (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/GPU_STRIKE4_RECEIPT.md`):**
   - Keep `<= 65` lines with dense, exact tables covering: guarded stage NVML/VRAM/teardown table, full 590-window WikiText-2 quality table (`BF16` vs `v3` vs `v4` ablations), interleaved decode `tok/s` + `tok/J` table (`BF16` vs `v3` vs `v4` eager vs `v4` CUDA-Graph vs `v4` Adaptive-Loop), `ClockGate` loop-contraction/flip/savings table, staged release SHA-256 + cold-reload receipt, and honest falsifications!
