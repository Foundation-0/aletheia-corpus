# Brief: `LPI-357` Strike ML-3 — Compiled `Inkling-2-Mini` Stage-2 Kernel Path + `O(5)` Block-UT Householder–WY (`LPI-362`) C11/AVX2 Prototype + Target Model Readiness Audit

**Strict Constraints (`H4` / `K-06` / Law 3):**
- **ZERO GPU access** (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`; local RTX 3080 is halted pending reset).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` and `gcc -O3 -march=native` (11th Gen Intel i9-11900H, 16 threads, AVX2/AVX-512) on CPU (`<2 GiB` peak RSS).
- **Zero bare `assert`s**. Verify 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) where deterministic.
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml3_compiled_kernels/`. Do NOT edit `cartography/` or git-push anything.

## Scientific & Engineering Targets (Stage 1 -> Stage 2 Readiness)

### Target 3A: Compiled Stage-2 Path for `Inkling-2-Mini` (`EXP-Q-LPI357-ML-BUILD-QUEUE`, Breaking the `6.8373 < 10 tok/s` Python Wall!)
- **Background (`LPI-353`, `Moissanite-Labs/quant#218` `c3599e3`):** Uncompiled Python `Inkling-2-Mini` `S-01` hit `4.508` PPL vs `99.831/105.445` baseline in `5.315 GiB`, but stopped at `6.8373 tok/s < 10 tok/s` due to Python dispatch overhead.
- **Task:**
  1. Locate the exact `Inkling-2-Mini` `S-01` script/receipt from `LPI-353` (search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` and `publish/siliquant*` or `Moissanite-Labs/quant` local clones) AND inspect the safetensors header + `config.json` of `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/`.
  2. Profile the exact bottleneck in `S-01` (dequantization / MoE expert dispatch / Python loop overhead / quantized matvec) and build a compiled **C11 + AVX2/AVX-512 packed W4/W8 + fused-slice MoE kernel** (plus optional Triton/CUDA kernel template ready to run the second GPU returns or on Modal H200/L4!).
  3. Benchmark our compiled C11 kernel vs pure Python/PyTorch CPU fallback on real `Inkling-2-Mini` layer shapes (exact numerical parity $\le 10^{-5}$ / exact integer parity on unpacked weights, plus real throughput in `GB/s` and projected `tok/s` at `5.315 GiB` active footprint!).
  4. **Kill Gate (`KG-ML3A`):** KILL if compiled kernel fails numerical parity vs reference (`max_abs_err > 1e-4`) OR delivers `< 2.0×` speedup over uncompiled CPU/Python dispatch on real `Inkling-2-Mini` layer shapes.

### Target 3B: `O(5)` Block-UT Householder–WY Memory Kernel (`LPI-362` Portal 6 `1-3.jpeg` + `math0#345` `M1` $S_5/\det=-1$)
- **Background:** `LPI-362` Portal 6 uses `O(5)` ($\det=-1$, $S_5$ odd-reflection parity, `NC^1`-complete core $A_5$) block-UT Householder–WY reflections ($H = I - V T V^\top$) for state transitions + `O(1)` Ring-KV/Bloom spill guards (`128 B`, `k=4`).
- **Task:**
  1. Implement an exact C11/AVX2 **Block-UT Householder–WY** kernel for $d=5$ (`O(5)` blocks across $N$ heads, preserving exact signed $\det = -1$ parity on odd reflection counts!) AND compare against:
     - Naive sequential Householder product;
     - Dense $5\times 5$ matmul baseline;
     - `2x2` Givens / `SO(4)` (`2T`-like) control.
  2. Verify exact orthogonality $\|H^\top H - I\|_\infty < 10^{-14}$ (FP64) / $< 10^{-6}$ (FP32), exact $\det(H) = (-1)^k$ parity check across 1,000 random & adversarial reflection chains, and measure `Mops/s` + `GB/s` throughput!
  3. **Kill Gate (`KG-ML3B`):** KILL if Block-UT WY violates orthogonality/$\det$ parity OR is slower than dense $5\times 5$ / sequential Householder at batch/head count $B \ge 64$.

### Target 3C: Real Cached Target Model Inventory (`LPI-357` Stage-2 Readiness Table)
- Inspect ONLY `config.json` + safetensors index headers (zero weight loading!) for the 5 cached `LPI-357` target bases on disk:
  1. `thinkingmachines/Inkling-2-Mini`
  2. `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16`
  3. `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16`
  4. `google/gemma-4-E4B-it` (+ `E2B-it`, `26B-A4B-it`)
  5. `Qwen/Qwen4-35B-A3B` (+ `meta-models/Muse-Glimmer-1.5-30B`)
- Report exact architectures, hidden/intermediate dims (flagging non-power-of-two widths where `LPI-361` Schröder prime QRD applies!), MoE expert counts/active params, disk footprints, and which models fit `8 GiB` RTX 3080 (post-reboot) vs Modal (`$32.64` rem) / HF Jobs (`$7.19` rem).

## Deliverables
1. Compiled C11/AVX2 kernels + Python harness in `strike_ml3_compiled_kernels/` (`o5_wy_kernel.c`, `inkling_w4_kernel.c`, `run_strike_ml3.py`, `results_ml3.json`).
2. Compact `<=30L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml3_compiled_kernels/FINDINGS.md` with exact benchmark numbers, parity checks, target model readiness table, and concrete PR target (`Moissanite-Labs/kernels` / `Moissanite-Labs/quant`).
