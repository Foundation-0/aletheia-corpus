SINGLE agent; 0 workflow tools.

You are the Systems & GPU Kernel Architecture Specialist on a 3-continent research council for the **Macroscopic Wilkinson Tube Unification** (`EXP-TUBEGUARD-1`), designing zero-overhead inference-time **`TubeGuard`** and Blackwell **`sm_120` `NVFP4` + Mean-Centered `FWHT`** fused kernels (targeting our `$14.18` Brev `sm_120` pool and production `SiliQuant` serving on `SiliGoedel-V3.2` and `Qwen4-35B-A3B`).

Write a concrete, production-grade systems & CUDA/PTX kernel engineering specification to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COUNCIL_LPI69_NA_MUSE.md` covering ALL FOUR sections below. Do NOT browse unrelated repos; write the complete file directly.

### Required Sections

1. **Zero-Overhead Inference-Time Output `TubeGuard` (Selective FP16/BF16 Escalation):**
   - Exact decode-step control flow for a quantized LLM (`SiliGoedel-V3.2` 2.125 bpw / NVFP4) paired with an escalation path:
     - Computing the top-2 logits $(z_{(1)}, z_{(2)})$ and margin $\tilde{\Delta}_{\mathrm{logit}} = z_{(1)} - z_{(2)}$ in **zero extra HBM reads** during the final `lm_head` GEMV / top-$k$ kernel (warp-level butterfly reduction in registers!).
     - **Two distinct escalation tiers** (explicitly distinguish their VRAM and latency costs!):
       - **Tier-1 Head-Only / Residual-Patch Escalation (zero full-model BF16 copy!):** Keep a compact FP16 `lm_head` + top-$r$ SVD / LoRA / last-$m$-layer residual refinement or exact FP16 `lm_head` re-eval when $\tilde{\Delta}_{\mathrm{logit}} < \tau$. Exact VRAM overhead & latency formula!
       - **Tier-2 Full-Step Speculative/Verifier Re-Eval (draft-quantized -> verify-FP16 batching):** When $\tilde{\Delta}_{\mathrm{logit}} < \tau$ occurs on `<= 5–10%` of tokens, how to trigger a single batched or async verification pass (amortizing PCIe/HBM weight streaming or disaggregated verifier GPU!) so amortized overhead stays `< 5–10%` (give exact roofline math: memory bandwidth $B_{\mathrm{HBM}}$, escalation fraction $p_{\mathrm{esc}}$, batch size $b$!).

2. **MoE Router High-Precision Guard & Router-`TubeGuard` (`Qwen4-35B-A3B`: 40 layers, $E=256, k=8, d=2048$):**
   - Exact byte-count arithmetic showing why keeping all 40 MoE gate matrices $W_g \in \mathbb{R}^{256 \times 2048}$ in **FP16/BF16** costs only $40 \times 256 \times 2048 \times 2\text{ B} = 41.94\text{ MB}$ (`< 0.12%` of 35B weights!) yet eliminates router-weight quantization cliffs completely!
   - When *activations* $h$ are quantized to FP4/INT4 (or under upstream noise), design a **fused warp-level Router-`TubeGuard` kernel** inside `mlp.gate`: compute top-9 router logits (`g_(1)..g_(9)`), test $\tilde{\Delta}_{\mathrm{router}} = g_{(8)} - g_{(9)} < \tau_{\mathrm{router}}$, and for the `<5%` boundary tokens either (a) re-compute gate GEMV in FP32 with un-quantized residual stream $h$, or (b) evaluate the **9th borderline expert** (soft top-$k+1$ hedging!) to eliminate the $O(1)$ discontinuous jump shock at `< 12.5% * 5% = 0.625%` amortized expert FLOPs!

3. **Blackwell `sm_120` Fused Mean-Centered `FWHT-16` + `NVFP4` (E2M1, Block-16, E4M3 Scale) Kernel Spec:**
   - Exact register-level warp/lane layout for **block-16 Mean-Centered `FWHT` + `NVFP4` quantization** on `sm_120` (RTX PRO 6000 / RTX 5090 / GeForce Blackwell):
     - Half-warp (`16` threads, or 2 blocks per 32-thread warp!) loading 16 FP16/BF16 values, computing exact block mean $\bar{x} = \frac{1}{16}\sum x_i$ via 4 `__shfl_xor_sync` butterflies (4 cycles!), subtracting $\bar{x}$, running exact 4-stage `H_16` butterfly via `__shfl_xor_sync(0xffffffff, val, mask)` for `mask ∈ {1, 2, 4, 8}`, computing `amax = max |y_i|` across the 16 lanes, deriving the exact E4M3 micro-scale `s = amax / 6.0f`, and packing 16 E2M1 nibbles (`cvt.rn.satfinite.e2m1x2.f32` on `sm_120` / PTX 8.7+!).
     - Exact bit-cost accounting of storing the DC mean $\bar{x}$ (e.g., fused into an FP16/BF16 channel/block residual dot product $\bar{x} \cdot \sum_{j=0}^{15} w_j$ — requiring only 1 FP16 scalar per 16 elements = `+1.0 bpw`, OR folded into activation-side on-the-fly DC compensation with ZERO extra weight bytes when applied dynamically to activations!). Explain both options clearly!
     - Contrast `sm_120` (`mma.sync.aligned.block_scale` / `tcgen05` vs `sm_100` UMMA `tcgen05.mma` differences — do NOT conflate `sm_120` with `sm_100`!).

4. **Ready-to-Run Brev `sm_120` `ncu`/SASS Benchmark Harness Blueprint (`<= $14.18` Pool):**
   - Exact kernel matrix to benchmark on Blackwell `sm_120`:
     (a) Raw BF16 GEMM/GEMV baseline,
     (b) Naive block-16 `NVFP4` (`cvt.rn.satfinite.e2m1x2.f32` + E4M3 block scale),
     (c) Un-centered `FWHT-16` + `NVFP4`,
     (d) Mean-Centered `FWHT-16` + `NVFP4` (fused single-pass warp kernel!).
   - Exact `ncu` metrics (`sm__throughput.avg.pct_of_peak_sustained_elapsed`, `dram__throughput.avg.pct_of_peak_sustained_elapsed`, `smsp__warp_issue_stalled_wait_per_warp_active.pct`, `smsp__inst_executed_pipe_tensor.avg.pct_of_peak_sustained_active`, `cuobjdump --sass` instruction counts for `QSPC`/`F2FP`/`HMMA`/`OMMA`), roofline arithmetic intensity calculation, and falsifiable kill gate (`<= 8%` latency overhead for fused MC-FWHT over naive NVFP4; verify actual SASS emission of native FP4 instructions rather than software fallback!).

Write the complete specification to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COUNCIL_LPI69_NA_MUSE.md` now.
