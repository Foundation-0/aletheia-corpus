VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: Fused, zero-materialization SQ4_E8Y (144 B / 256w) decode/prefill inference kernels (Triton/CUDA GPU + C11 AVX-512F/AVX2 CPU) exploiting activation-side O(K) Hadamard H_8 + D_a^{-1} pre-transform, integrated directly into Moissanite-Labs/siliquant as a drop-in runtime for our live ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw and ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw Hugging Face checkpoints.
WHY_FRONTIER_ULTRA: Designing a bit-exact, register-fused E8Y codebook/superblock unpack+dot kernel in both Triton/CUDA and C11 AVX-512F that folds right-H_8 Hadamard and column-scale inversion onto the O(K) activation vector (eliminating O(MK) weight materialization) and beats dense BF16 decode bandwidth on real 4B–9B model shapes requires frontier kernel engineering.
ANTI_ROTE_CONFIRMATION: Zero standalone textbook cert repos and zero rote Lean codification; 100% real production inference engine shipping directly into Moissanite-Labs/siliquant and live Hugging Face models.

# Frontier Mission 5: Fused Zero-Materialization `SQ4_E8Y` Inference Kernels (Triton/CUDA + C11 AVX-512F) for `Moissanite-Labs/siliquant` & Live HF Flagships

**Context:** Our live flagship quantized checkpoints are ALREADY staged under:
- `[REDACTED_SECRET:unix_home_path]/hf-releases/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw/siliquant_e8y_runtime.py`
- `[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw/siliquant_e8y_runtime.py`
and production repo `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (`Moissanite-Labs/siliquant`).

Currently `siliquant_e8y_runtime.py` unpacks packed `[M, n_sb, 144] uint8` `SQ4_E8Y` weights into a full dense `BF16` matrix in Python and multiplies by `_H8_BASE` on EVERY forward pass — throwing away both VRAM bandwidth and decode latency!

## Key Algebraic & Systems Optimization
In `SQ4_E8Y-PCWSC-v2`, quantized linear layers store $Q \approx (W D_a) H_8$ in `144 B / 256w` superblocks (`4.504 bpw`).
Instead of dequantizing $W \approx Q H_8^\top D_a^{-1}$ in $O(MK)$ memory traffic on every token:
1. Pre-transform the **activation vector/batch** $X \in \mathbb{R}^{B \times K}$ ONCE in $O(BK)$ using an ultra-fast fused column-scale + 8-point Walsh-Hadamard butterfly:
   $$\tilde{X} = (X D_a^{-1}) H_8 \quad (\text{check exact transpose/sign convention directly against } \texttt{siliquant\_e8y\_runtime.py}!).$$
2. Compute $Y = \tilde{X} Q^\top$ via **fused zero-materialization kernels** reading packed `144 B / 256w` bytes straight into registers without EVER materializing the $M \times K$ BF16 weight matrix in DRAM/VRAM!

## Concrete Engineering Objectives (Ship Real Production Code in `[REDACTED_SECRET:unix_home_path]/Projects/siliquant`)
1. **Exact Specification Parity First:**
   - Read `[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw/siliquant_e8y_runtime.py` (145 lines) and `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` thoroughly.
   - Prove algebraically & test numerically that activation-side pre-transform + direct $Q$ matvec/matmul matches `unpack_sq4_e8y` + `F.linear` to machine epsilon (`max_abs_err <= 1e-5` in FP32, exact BF16 parity across real `Qwen3.5-9B` and `Gemma-4-E4B` projection shapes: `(4096, 4096)`, `(12288, 4096)`, `(4096, 12288)`, `(2560, 10240)`, plus non-square / odd batch sizes `B = 1, 2, 4, 8, 32, 128`!).
   - Verify ZERO `0.0039` drift regression or layout bug on real packed layer tensors (use synthetic random packed tensors + if local RAM allows, test a single small safetensors slice WITHOUT ever loading a full 11GB model on local 31GiB RAM!).
2. **Engine A — Blazing-Fast C11 + AVX2 + AVX-512F Zero-Materialization CPU Kernel (`libsq4e8y.so` + ctypes/Python drop-in):**
   - Strict C11 (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`), ASan/UBSan clean, zero memory leaks, safe multi-thread optional (`OMP_NUM_THREADS=1` deterministic default + clean multi-thread scaling benchmark!).
   - Register-fused `144 B / 256w` superblock decode + FMA accumulation in ZMM (`AVX-512F`) / YMM (`AVX2`) + scalar fallback.
   - Benchmark real single-token decode (`B=1`) and prefill (`B=32`) latency & GB/s on real `Qwen3.5-9B` & `Gemma-4-E4B` linear layer shapes vs PyTorch dense `FP32`/`BF16` AND vs current `siliquant_e8y_runtime.py` Python unpack! Target **massive (`>=5x–20x`) speedup over Python unpack AND faster-than-FP32/BF16 CPU decode**!
3. **Engine B — Production Fused Triton GPU Kernel (`sq4_e8y_triton.py`) for H200 / RTX / A100 / L40S:**
   - Write a clean, autotuned, split-K / warp-specialized **Triton** fused `SQ4_E8Y` decode (`B=1..8`) & matmul (`B>=16`) kernel reading packed `[M, n_sb, 144]` uint8 directly in SRAM/registers (zero dense weight materialization!) + fused activation-side `D_a^{-1} H_8` Triton kernel.
   - Verify numerical parity & syntax/compilation cleanly on local host (respecting `K-06` — if GPU is idle/usable via `host_resource_guard.py --min-mem-gib 10 --require-gpu-idle`, run a quick small-shape CUDA/Triton parity check; otherwise verify Triton IR/CPU-equivalent parity cleanly and provide a 1-command H200 benchmark script for `ml-flagship-hf-builder`!).
4. **Drop-In `SiliQuantE8YLinear` Replacement & PR to `Moissanite-Labs/siliquant`:**
   - Package cleanly into a new branch & PR on `Moissanite-Labs/siliquant` (checking open PRs first so zero conflicts!), including drop-in `siliquant_e8y_runtime.py` upgrade (auto-selects Triton GPU -> C11 AVX-512F/AVX2 -> clean PyTorch fallback), full unit/parity/mutation tests, `aletheia audit-check PASS`, `apros` README/PR prose (`0` internal IDs, `0` host paths, `0` secrets, `WEIGHTS=0`).
   - Write a crisp `<=25`-line handoff receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_SILIQUANT_SQ4_E8Y_FUSED_KERNELS_DEC12.md` with exact PR URL, benchmark speedups, and drop-in instructions for `ml-flagship-hf-builder` to bundle into our HF flagship model repos!
