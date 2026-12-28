You are a systems, CUDA SM 86 kernel, and inference-architecture researcher running real-silicon experiments on this host's NVIDIA RTX 3080 Laptop GPU (SM 86, 8 GB VRAM, 31 GiB system RAM).

Working directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm
Create this directory and keep ALL code, results, logs, `deliverable/`, and `GPU_STRIKE3_RECEIPT.md` inside it.

### CRITICAL HOST & SAFETY CONSTRAINTS (NON-NEGOTIABLE)
1. **GPU Guard (`K-06`):** EVERY GPU-touching command MUST be wrapped via:
   `PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 OMP_NUM_THREADS=2 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
   (or for standalone CUDA C++ binaries, pass the compiled binary after `--`).
2. **VRAM & Teardown:** Keep peak GPU VRAM strictly `<= 5.5 GiB` (out of 8 GiB!). Always initialize `cuda:0` before `reset_peak_memory_stats`, release tensors + `torch.cuda.empty_cache()` before exit, verify `torch.cuda.memory_allocated() == 0`, AND log `nvidia-smi` exit memory (`< 50 MiB`!).
3. **Real NVML Power & Energy:** Record real NVML `nvml_avg_power_w`, `energy_j_per_tok` / `mJ/vector`, `energy_tok_per_j`, and `energy_wh_run` on EVERY GPU stage, WITH the honest disclaimer that NVML reports laptop GPU board power only (excluding CPU/RAM).
4. **`WEIGHTS=0` in `expedition/` & Offline Only:** Use `HF_HUB_OFFLINE=1` ONLY from local cache (`$HOME/.cache/huggingface/hub/`). NEVER download models from the internet and NEVER save `.safetensors`, `.bin`, `.pt`, `.pth`, `.ckpt`, or `.gguf` weight files anywhere under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!
5. **CodeQL & R4 Hygiene Built-In:**
   - In EVERY `.cu`, `.cuh`, `.cpp`, `.hpp` file, use `std::size_t` / `uint64_t` for ALL dimension, stride, offset, and byte-size multiplications (ZERO signed `int` widening to `size_t` / `cpp/int-overflow` hazards!).
   - In EVERY `.py` file, use ZERO bare `assert` statements (`if not ...: raise RuntimeError(...)` instead) and verify CPU scripts pass under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - Do NOT mention any model/vendor/CLI/agent names or internal IDs (`LOCAL*`, `GPU_STRIKE*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `sprint_dec`) or `/home/` paths anywhere inside `deliverable/`!

### Context From Previous Real-Silicon Benchmark (Read First, Do Not Modify!)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/GPU_STRIKE2_RECEIPT.md` and its `src/` CUDA kernels:
- Previously on this exact RTX 3080 SM 86:
  - `Scalar-4` hit `242–325 GB/s` (`2.72–3.57x` FP16 at `B=1`, `1.40–1.73x` at `B=4`, `B*=6–8`).
  - `LUT-4 v1` hit `150–191 GB/s` (`1.56–2.18x` hot, `1.78–2.34x` flushed at `B=1`, `0.83–1.19x` at `B=4`, `B*=4–5`).
  - Yet on 12 full Qwen attention matrices, `LUT-4` (`0.061075` output err) & `Mixed-4` (`0.060714`) beat `NF4` (`0.071524`, `-14.6%`), `v3` (`0.070623`, `-13.5%`), `RTN-INT4` (`0.090745`), and `W80` (`0.095013`) decisively!

### Three Razor-Sharp Real-Silicon Experiments

#### Experiment 1 — SM 86 `LUT-4 v2` Bandwidth-Wall Breaker (Closing the `191 -> 325 GB/s` Gap!)
Engineer an upgraded SM 86 CUDA C++ `LUT-4 v2` W4A16 GEMV/GEMM kernel (`B = 1, 2, 4, 8, 16`) that attacks the codebook-lookup & unpack bottleneck directly:
- Compare at least two microarchitectural designs on SM 86 and keep the winner:
  - **Design A (Byte-Pair 256-entry `half2` LUT in shared memory + `uint4` 128-bit weight loads):** Preload a 256-entry `half2` table (`1,024 B` in shared memory, mapping each packed byte `(hi_nibble, lo_nibble)` directly to a `half2` weight pair!), load 16 bytes (`uint4` = 32 weights) per thread, unpack each byte via `__byte_perm`/shift into a single `half2` lookup + `__hfma2` / FP32 FMA (`x_even * w_even + x_odd * w_odd`)! Cuts table lookups by `2x`!
  - **Design B (Warp-Register `__shfl_sync` 16-entry codebook + `uint4` loads):** Hold the 16-entry FP16/FP32 codebook across warp lanes `0..15` in registers and decode nibbles via `__shfl_sync(0xffffffff, lut_val, nibble)` + register-tiled cross-batch `B=1,2,4,8,16` accumulation!
- Benchmark the winning **`LUT-4 v2`** head-to-head against **`LUT-4 v1`** (copied cleanly for local comparison), **`Scalar-4`**, and **BOTH FP16 cuBLAS APIs (`cublasHgemm`/`cublasGemmEx` and PyTorch `F.linear`)** in BOTH `hot` and `L2-flushed` regimes across all 5 shapes (`4096x4096`, `4096x11008`, `11008x4096`, `4096x14336`, `14336x4096`) and `B in {1, 2, 4, 8, 16}`!
- Measure: latency (µs), effective bandwidth (GB/s), speedup vs faster FP16 API, exact crossover `B*`, and real NVML `mJ/vector` & `W`.
- **Numerical Verification:** Check BOTH (i) `0` bit diffs against ordered CPU FP32 reference across all shapes/batches, AND (ii) relative L2 error `<= 1e-5` & relative infinity error `<= 1e-5` against FP64 accumulation!
- **Falsifiable Target:** Does `LUT-4 v2` break `>= 220–280 GB/s` (`>= 2.2x–3.0x` FP16 hot at `B=1`, `>= 1.15x` at `B=4`, `B* >= 5–7`)? Report exact wins AND exact hardware stall limits honestly!

#### Experiment 2 — FIRST Real End-to-End LLM Autoregressive Decode & Quality Benchmark (`Qwen2.5-1.5B-Instruct`) + `Dory-2.0-4B` Layerwise Real-Weight Fidelity Blueprint
1. **End-to-End Real LLM (`Qwen/Qwen2.5-1.5B-Instruct`, cached locally offline at `$HOME/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct`):**
   - Load the model cleanly in FP16 (`~3.1 GiB` VRAM, well under `5.5 GiB`!) and build in-memory W4A16 quantized copies (quantizing ALL `28 * 7 = 196` Transformer linear layers: `q/k/v/o/gate/up/down_proj`; keep embeddings & `lm_head` in FP16 — state this explicitly!):
     - Arm 0: **FP16** native baseline (`torch.nn.Linear` / cuBLAS),
     - Arm 1: **`SphereMap v4 LUT-4 v2`** (using our custom SM 86 `LUT-4 v2` CUDA kernel wrapped cleanly via `torch.utils.cpp_extension` or `ctypes` + raw PyTorch CUDA pointers!),
     - Arm 2: **`NF4`** (exact standard NF4 4-bit quantization levels + blockwise scale, evaluated both for exact quality AND speed via the same `LUT-4 v2` kernel since NF4 is also a 16-entry LUT!),
     - Arm 3: **`RTN-INT4`** (`Scalar-4` uniform symmetric/asymmetric 4-bit quantization using the fast `Scalar-4` kernel!).
   - **Real End-to-End Quality Evaluation:** Evaluate on a deterministic local held-out multi-domain text benchmark (`>= 4,096` real tokens covering clean technical prose, mathematics, and Python/C++ code — stored directly in `results/eval_corpus.txt` for 100% offline reproducibility!):
     - Exact **Perplexity (PPL)**, **mean token-level KL divergence `KL(p_FP16 || p_Q)`**, **top-1 next-token agreement (%)**, and **top-5 agreement (%)** for FP16 vs `LUT-4 v2` vs `NF4` vs `RTN-INT4`!
     - Also report exact GPU model memory footprint (`MiB` weights + KV cache) for each arm!
   - **Real End-to-End Autoregressive Decode Benchmark (`B = 1` and `B = 4`, prompt lengths `128` and `512`, `64` newly generated tokens with real KV cache, greedy deterministic decode):**
     - Time with CUDA events (`ms/tok`, **`tok/s`**) AND real NVML (`W`, **`mJ/tok`**, **`tok/J`**, `Wh`, `peak MiB`)!
     - Also measure how much of the end-to-end step time is spent in linear projections vs attention/norms/Python dispatch (and test `torch.cuda.CUDAGraph` decode step if feasible without exceeding 5.5 GiB — if CUDA-graph capture succeeds, report BOTH eager and CUDA-graph `tok/s` and `tok/J`!).
     - Honest falsification check: report exact wall-clock `tok/s` and `tok/J` ratio vs FP16 (whether `> 1.0x` or `< 1.0x`, and isolate exact bottleneck!).
2. **`Dory-2.0-4B` (`nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`, cached at `$HOME/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`) Streaming Layerwise Real-Weight Fidelity Audit:**
   - Stream safetensors shards layer-by-layer (NEVER loading the full 8 GB model into VRAM — peak VRAM `<= 1.5 GiB`!) across all real projection families in `Dory-2.0-4B` (inspect `config.json` and tensor names first: attention, MLP, Mamba/SSM/hybrid layers if present!).
   - Evaluate `SphereMap v4 LUT-4` vs `SphereMap v3` vs `NF4` vs `RTN-INT4` on a representative stratified sample of `>= 24` real matrices across every layer type and depth (early/mid/late), reporting weight relative error, activation-weighted output relative error (using real cached/random-matched-covariance activations), cosine similarity, and exact bits-per-weight (`bpw`) — producing a concrete quantitative recipe (`results/dory2_4b_quant_blueprint.json`) for building `Dory-2.0-4B-SphereMap-v4-LUT4`!

#### Experiment 3 — Real-LLM Hidden-State `TRIAD-GAUGE` (`N` vs Effective Rank `r_eff` vs `d`) + Real-Logit `ClockGate` `0`-Flip Early Exit!
Capture real intermediate hidden states `h_l` (`l = 0..27`, `d = 1536`) and real layerwise projected logits `z_l = lm_head(rmsnorm(h_l))` from `Qwen2.5-1.5B-Instruct` on held-out real prompts (`>= 512` token positions):
1. **Real-Logit `ClockGate` Early-Exit Audit:**
   - Compare **certified `ClockGate` stopping** (using the true remaining-layer drift bound / empirical calibrated Lipschitz bound vs certified exact remaining-delta oracle + strict calibrated bound!) against **uncertified residual-norm stopping** and **empirical entropy/HALT stopping** across all `28` layers!
   - Report exact **top-1 token flip rate (`flips / total`)**, **exact layer compute saved (%)**, and **honest distinction between certified exact-bound `0`-flip vs calibrated-bound out-of-sample flips** (use a strict 50/50 prompt split: calibrate on first half, evaluate strictly out-of-sample on held-out second half!).
2. **Real-LLM `O(d)` Gauge Obstruction (`Procrustes` vs Shared Canonical Frame `W_0` on Real Hidden States):**
   - Measure the **exact singular value spectrum and participation-ratio / 99%-energy effective rank `r_eff`** of real `Qwen2.5-1.5B` hidden states (`d = 1536`)!
   - Apply a real random `O(d)` gauge transform (representing an unaligned peer executor) across 5 seeds, and evaluate exact top-1 / top-5 key-value cartridge retrieval (`K = 128` real distinct keys) for:
     - `self` (no transform),
     - `raw` (unaligned `O(d)` swap),
     - `Procrustes(N)` sweeping `N in {16, 32, 64, 128, 256, 512, 1024, 1536}`,
     - `shared W_0` (shared canonical orthonormal anchor frame, `N = 0` probes!),
     - `shuffle` null!
   - **Test the `SOP-25` Effective-Rank Hypothesis:** Does real LLM hidden space's low effective rank `r_eff << 1536` let Procrustes succeed well below `N = 1536` (and at what exact `N*`?), OR does the tail spectrum hurt exact key retrieval until `N ~ d`? Report exact retrieval accuracy curve vs `N` and `r_eff`!

### Deliverable Packaging & Receipt
- Package clean `deliverable/` (`README.md`, `BENCHMARK.md`, `src/`, `results/`, `reproduce_cpu.sh`, `SHA256SUMS`) with:
  - ZERO `/home/` paths, ZERO secrets, ZERO model/vendor/CLI/agent names, ZERO internal IDs, ZERO weights/ELF binaries/pycache!
  - Pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` and `deliverable/BENCHMARK.md --dupes --strict` (`0 failures, 0 warnings`).
  - Pass `sha256sum -c SHA256SUMS` 100%.
- Write concise executive receipt (max ~65 lines, high-signal tables!) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/GPU_STRIKE3_RECEIPT.md`
  with stage table (wall time, NVML W, Wh, peak MiB, torch exit bytes, nvidia-smi exit MiB), Exp 1 `LUT-4 v2` vs `LUT-4 v1` vs `Scalar-4` vs `FP16` table, Exp 2 `Qwen2.5-1.5B` real PPL / KL / top-1 / `tok/s` / `mJ/tok` / `tok/J` table + `Dory-2.0-4B` layerwise table, Exp 3 real-LLM `ClockGate` + `TRIAD-GAUGE` `N` vs `r_eff` curve, honest falsifications, and manifest SHA-256!
