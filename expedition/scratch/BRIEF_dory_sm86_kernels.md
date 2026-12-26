# Brief: `@dory-sm86-kernels` — Clean-Room `sm_86` 1-Pass Graphed W4A16 GEMV + Self-Speculative Loop/Suffix Draft Engine for Dory 2.0 4B (`LPI-339b`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (<=120L slices) before starting.

## Mission (Zero-Neutrino Clean-Room Apache-2.0 Inference Engine for Dory 2.0 4B on RTX 3080 Laptop `sm_86`)
While `@dory-stage1a-core` holds the GPU for Stage-1A weight download/calibration/quantization, build and rigorously verify the **two high-leverage clean-room inference engines** tailored to **exact `NVIDIA-Nemotron-Labs-Dory2.0-4B` matrix dimensions** (read exact shapes from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_raw/header_model-00001-of-00002.safetensors.json` & `header_model-00002-of-00002.safetensors.json`!):

1. **Clean-Room `sm_86` 1-Pass CUDA-Graphed W4A16 GEMV Kernel (`M = 1..8`) + `G6` Split-K (`M >= 16`):**
   - Directly cures `CrystalSpec v6`'s `B=1` eager dispatch wall (`143.5s` W4 vs `90.4s` BF16 on 252 layers!) for Dory 2.0 4B's 52-layer (`k=4 -> 124` effective layers!) decode path on **`sm_86` (RTX 3080 Laptop, 8 GiB VRAM, `384 GB/s` memory bandwidth)**.
   - Implement clean-room CUDA C++ (`dory2_w4a16_gemv_sm86.cu`, compiled cleanly with `nvcc -O3 -arch=sm_86` / PyTorch extension or ctypes `.so`) + Triton comparison baseline supporting:
     * Symmetric/asymmetric group-128 INT4 packed weights (`uint32` 8×4-bit nibbles, optional per-group FP16/BF16 scale & zero-point, optional `H_128` Hadamard sign/coset compatibility `KG-335G-5`!).
     * 1-pass warp-reduction GEMV for `M = 1..8` (minimizing global memory writes & launch overhead) fully **CUDA-Graph capture-safe** (zero host syncs, static workspace buffers!).
     * `G6` split-K / tiled path for prefill & speculative verify batches (`M = 16..256`).
     * Exact Dory 2.0 4B shapes extracted directly from the real safetensors headers (`hidden_size=3072`, GDP `in_proj`/`out_proj`, NoPE GQA `q/k/v/o`, `relu²` MLP `up`/`down`, plus `lm_head`).
   - **GPU Lock Discipline (`K-06`):** Do ALL code authoring, shape extraction, C++/CPU suffix engine builds, and `nvcc` compilation on **CPU FIRST** (zero GPU usage while `@dory-stage1a-core` is active!). Only run the tiny `<100 MiB` `sm_86` numerical parity + bandwidth microbenchmark inside `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 180 -- ...` when the GPU lock is idle!

2. **Clean-Room `<50 µs` SuffixAutomaton + `Daughter A4` (`PostBlock-Shift-Ptr`) + `k=1/2→4` Loop-Draft + `KG-335G-1` 1-Bit Loop-Exit Engine:**
   - Build a clean, standalone, zero-external-dependency engine (`dory2_fast_draft.py` + optional fast C/C++ shared library `suffix_draft.c` compiled with `gcc -O3` via `ctypes` for guaranteed `<50 µs` per-step CPU latency!) combining:
     * **Exact online SuffixAutomaton (`O(1)` amortized append)** + **`Daughter A4` (`PostBlock-Shift-Ptr`)** structural pointer predictor + **Tier-1 top-K shortlist** for zero-VRAM draft proposals on math, code, and structured text.
     * **`k=1/2 -> 4` Self-Speculative Loop-Draft Scheduler** with **`KG-335G-1` 1-bit Waiting & Beating early-exit gate** (`w_A + w_B = |x - y|`, dynamic draft horizon, exact lossless rejection-sampling / greedy verification so output distribution is **mathematically bit-identical** to full `k=4` target!).
     * **`TWCR-v1` `relu²` `XOR` Piano-Roll Tracker** (compact 1-bit active-neuron mask delta tracker for Dory 2.0's 23 `relu²` MLP layers).
   - **Exact R4 3-Mode Verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts):**
     * Prove **0-mismatch lossless token equivalence** on both greedy and seeded stochastic rejection sampling against sequential `k=4` target!
     * Benchmark real CPU latency (`p50`/`p95`/`p99` in microseconds) on multi-KB code/math token streams (Kill Gate: `p95 < 50 µs/step`!).
     * If GPU lock is free, benchmark real `sm_86` W4A16 GEMV parity (`max_abs_err < 1e-2` vs FP16 dequant matmul) AND achieved `GB/s` (% of RTX 3080 Laptop peak bandwidth) + CUDA-Graph 124-layer dispatch overhead (`ms/tok` projected for `k=4` Dory 2.0 4B!).

## Workdir & Constraints
- Workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_sm86_kernels/`
- Strict `H4`: ZERO Claude calls. ZERO Neutrino binaries/code — 100% clean-room Apache-2.0 code written from first principles!
- Strict `K-06` OOM safety: Peak RAM `<2 GiB`, zero large model weights loaded by this worker.
- Write concise report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_SM86_KERNELS_REPORT.md` with exact benchmark tables, parity checks, and SHA-256 digests.

End by posting a concise `<=8L` (`<=1,500 B`) `[done]` summary to `@coordinator` on the board with report path, SHA-256, and key numbers, then call `swarm_wait`.
