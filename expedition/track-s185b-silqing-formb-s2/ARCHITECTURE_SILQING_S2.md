# Silqing Stage-2 (`Track S185b / EXP-Q83b`) Architecture & Silicon Optimization Spec

## 1. Ground-Truth Baseline Reuse & Immutable Stage-1 Contract
- **Immutable Stage-1 Archive:** `$HOME/Projects/expedition/track-s185-silqing-formb-native/` remains strictly untouched.
- **0.0 s Pack Reuse:** Stage-2 reuses the staged zero-anchor binary pack `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12,067,738,528 B`, `hot=1705`, `cold=1367`, `crc=0x1d7531de`) directly via `mmap`/`pread` without full safetensors repacking.
- **Verified Auxiliary Tail Integrity:** Stage-1 `p1b_msg_mg` (`lp=10, 11`) inside `inkling2_formb.slqi` verified bit-identical (`0 / 147,456` differing uint16 elements) to Form-A reference.

## 2. Stage-1 Failure Diagnosis (Empirical Root-Cause Localization)
Diagnostic ablations against the FP32 `Inkling2Loop` reference established exact root causes for all four Stage-1 failures:
1. **`KG-SQB1` Parity (`b1=0.011947`, `b16=0.782062`) & `B=16` SECDED DED (`118`):**
   - `BF16` KV cache truncation (`2 B/elem`) alone explained `b1_seq` error (`0.011946 -> 0.000009`, `1,327x` improvement) and per-token routing cliff sensitivity (`tok=184`: `12.041 -> 0.000285`, `tok=107`: `0.376 -> 0.000010`) when replaced with `FP32` KV (`108.0 MiB` at `T=192`, total VRAM `<= 6.185 GiB < 6.2 GiB`).
   - `B=16` BF16 `wo_ud` GEMM (`gemm_b16_bf16_mma_fast_sm86`) truncated activations to a single `BF16` (`7`-bit mantissa), causing `[1]=0.381` and `[12]=4.357` drift.
   - `B=16` quantized MMA kernels (`batch64`, `gemm_b16_3bpw_mma_sm86`, `gemm_b16_45bpw_mma_fast_sm86`) pre-multiplied `sv * w_sc` into `FP16` prior to `mma.sync`, truncating sub-`1e-3` weights (`[3]=0.112`, `[9]=0.770`).
   - `dispatch_moe_layer` (`B > 1`) omitted `cudaEventRecord(ev_moe_done_, stream_main_)` and `update_hyst2_slot` reused a single `128 B` `h_upd` staging slot per layer, allowing `stream_dma_` to overwrite active hot weights in `d_p4_hot_` (`secded_ded = 118`).
2. **`KG-SQB2` Caching & Lookahead (`chatter_cut=0.6593`, `p223a_recall=0.4469`):**
   - Stage-1 `HYST_2` (`min_ontime=4`, `theta_hi=1.25`, `decay=0.95`) thrashed cold-start hubs (`1512` swaps vs `4218` LRU on 127 WT2 tokens).
   - Stage-1 `P223a` 2-layer proxy MLP only achieved `0.323..0.447` recall. Replacing it with coalesced `l-1` normalized-residual x true `W_router[l]` lookahead + `(p-1)` active union achieves `0.841` (`top_m=16`) to `0.924` (`top_m=24`).
3. **`KG-SQB3` Riccati-Cayley (`max_rho=3.4163`, `min_cos=0.0859`, `GSM K=4=1.4769`):**
   - Raw `Inkling2Loop` exhibits a pretrained `K=2 -> K=3` phase jump (`cos(o1, o2) = 0.289`, `rho=3.31`), then contracts/overshoots at `K=4/5` (`wt2 K=3=1.359 -> K=4=1.460`). Stage-1 perturbed `p=2` (`K=3`) and applied unprojected `alpha=0.25`/`gamma=0.35` inside every loop layer at `p >= 3`.
4. **`KG-SQB4` Silicon Bottlenecks (`20.85 tok/s B=1 K=3`, `52.95 tok/s B=16 K=3`):**
   - `B=1 K=3` (`47.96 ms/tok`): `cold=18.35 ms` (serial 8-thread pthread wakes + sync H2D/D2H, `0.72 ms/exp`), `hyst=5.70 ms`, `hot=5.15 ms`, `rtr=3.98 ms`, `cay=3.92 ms`, `aproj=3.57 ms`, `o=2.42 ms`.
   - `B=16 K=3` (`18.89 ms/tok`, `302 ms/step`): `cold=9.37 ms/tok` (`253` serial CPU cold + `62` serial GPU cold), `hot=6.09 ms/tok` (`batch64` running `16`-wide MMA for `cnt=1..2` experts at `46 GB/s`).

## 3. Stage-2 Fixes A-D Engineering Design

### Fix A: Bit-Tight Parity (`<= 1e-3`, target `< 5e-4`) & `0` SECDED DED
- **FP32 KV Cache:** Allocate `float* d_kv_cache_` (`72 x T_max x 1024 x 2 x 4 B`, `108.0 MiB` at `T=192`); read/write `FP32` directly in `inkling2_qkv_norm_kv_write_sm86` and `inkling2_attn_relbias_sink_split_sm86`. Total live VRAM remains `<= 6.185 GiB < 6.2 GiB`.
- **Dual-Split BF16-Pair `wo_ud` MMA (`B > 1`):** Convert FP32 activations into transposed `(xb_hi_T, xb_lo_T)` BF16 pairs (`b0 = float2bfloat16(x)`, `b1 = float2bfloat16(x - bfloat162float(b0))`) and evaluate via `ldmatrix.x4` + `ldmatrix.x2.trans` + `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32`.
- **Exact Integer-Decode + Post-MMA FP32-Scaled Quantized GEMMs (`4.5 bpw` & `3.125 bpw`):** Decode exact integer weights (`[-8..+7]` for 4.5 bpw, `[-4..+3]` for 3.125 bpw) to `FP16` without rounding, accumulate `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32` over `(a_hi_T, a_lo_T)`, and apply `fmaf(acc, fp16_to_f32(w_sc), sum)` in `FP32` outside MMA.
- **DMA & Swap Ring Synchronization:** Record `ev_moe_done_` after EVERY `dispatch_moe_layer` (`B=1` and `B>1`), and index `64`-slot pinned ring buffers for `h_upd` and `hot_mask` inside `h_dma_stage_` (flushing on wrap) so `stream_dma_` never races `stream_main_` or clobbers active swaps.
- **Compiler & SASS Hygiene:** `<= 48` registers/thread (`__launch_bounds__(128, ...)`), `0 B` spill/stack, `0` SASS `LDL`/`STL`, `0` dynamic CUDA allocations over 1,000 steps.

### Fix B: `P231a` Monna `2^7 = 128` `HYST_2` + Real-Router `P223a` Lookahead
- **Monna `2^7=128` Dyadic Ultrametric `HYST_2`:** Map expert IDs `e in [0..127]` via 7-bit bit-reversal `monna7(e)` into 16 dyadic ultrametric balls (`monna7(e) >> 3`). Co-activated ball peers contribute ultrametric ball cohesion (`monna_bonus = 0.5`), combined with hysteresis parameters `min_ontime = 24`, `theta_hi = 3.5`, `decay = 0.992`, `hyst_margin = 5` against proven hot experts (`hits[ve] > 0`) and fast eviction (`hits[eid] >= 2`) of zero-hit cold-start slots (`hits[ve] == 0`), keeping `[6..17]` `3.0x` loop weight and `kirchhoff_imbalance == 0`.
- **Real-Router `P223a` Lookahead:** Replace 2-layer MLP with coalesced `uint4` `p223a_exact_router_lookahead_sm86` computing `RMSNorm(d_h_cur) * post_attn_norm[nl] @ W_router[nl] + bias[nl]` (`top_m = 20`) unioned with previous-pass `(p-1)` active bitmask (`p >= 1`), asynchronously pre-staging predicted cold experts (`stream_dma_` into GPU prefetch buffers during layer `nl` attention / CPU `__builtin_prefetch`), targeting `router_prefetch_recall >= 0.85` and measured `cold_stall_frac <= 0.35`.

### Fix C: Contractive Riccati-Cayley Increment Damper & Calibrated Adaptive Halting
- **Zero `K <= 3` Drift:** Leave passes `p in {0, 1, 2}` (`K=1, 2, 3`) completely unmodified (`alpha_p3 = 0.0`, `beta_p3 = 1.0`, zero inner Cayley at `p <= 2`, guaranteeing `k3_wt2_drift == 0.000 <= 0.02`).
- **Extrapolation Contraction (`p >= 3`, `K=4, 5`):** After loop exit `F(h^{(p)})`, apply:
  `h^{(p+1)} = h^{(p)} + eta_p * min(1.0, rho_guard * ||delta_{p-1}|| / (||Pi_keep(F(h^{(p)}) - h^{(p)})|| + 1e-6)) * Q_Cayley(alpha) * Pi_keep(F(h^{(p)}) - h^{(p)})`
  where `Pi_keep = Q_keep Q_keep^T` (`S97` rank-64 subspace projection, `s97_keep_leak_rel <= 1e-6`, `0` bulk expert changes, `0` backprop bytes), `Q_Cayley(alpha)` is orthogonal skew-symmetric Cayley rotation, and `(eta_4, eta_5, alpha, rho_guard)` are calibrated ONLY on the disjoint `cal` slice (`wt2_val`, `cd_cal`, `gsm_cal`) to satisfy on held-out splits (`p >= 3`): `max_rho_hat < 0.618034`, `max_step_ratio < 1.5`, `min_exit_cos >= 0.75`, `l17_k4_cos >= 0.85`, and `K=4` NLL strictly below `S183c` (`WT2 < 2.886044`, `CD < 1.490299`, `GSM < 1.283221`).
- **Calibrated Adaptive Halting (`K in {1..5}`):** Evaluate a logit-entropy + normalized-exit-residual halting gate calibrated strictly on the disjoint `cal` slice across `(tau_res, tau_ent)` thresholds, reporting a full held-out Pareto table (`mean_K`, `WT2_drift`, `CD`, `GSM`) and honestly reporting any Law-4 accuracy/depth trade-off boundary.

### Fix D: Profile-Driven `sm_86` + `i9 AVX-512` Speedup & Roofline Accounting
- **`B=1` Optimizations:**
  - `uint4` vectorized loads + `2`-row activation-sharing ILP for `4.5 bpw` and `BF16` GEMVs (`gemv_b1_45bpw_2row_u4_sm86`, `gemv_b1_bf16_2row_u4_sm86`) and coalesced `uint4` router kernel.
  - Persistent single-launch multi-expert `B=1` MoE `w13` + `swiglu` + `w2_reduce` (fusing `exp_y` accumulation directly via reduction/atomicAdd, eliminating `d_exp_y` + `reduce_batch8` launch), plus `P223a` async `stream_dma_` GPU pre-staging of predicted cold experts into `d_p7_` cold ring overlapped with layer attention.
  - Lock-free spin-hybrid 8-core `AVX-512` worker pool (`silqing_avx512.c` 2-row ILP matching `0` ULPs) sharing quantized `act1` across remaining un-prefetched cold experts asynchronously overlapped with GPU `hot` execution.
  - Static per-layer **CUDA Graph** capture (`stream_main_`) with device-resident `d_seq_pos` scalar avoiding per-kernel host launch latency for dense + router + hot MoE subgraphs.
- **`B=16` Optimizations:**
  - **Bucketed Batched MoE Dispatch:** Group active GPU experts (`hot` + `gcold`) by token multiplicity `cnt[eid]`:
    - `cnt == 1`: single coalesced multi-expert `dp4a22` kernel reading active token `b_idx[e]` at full GDDR6 bandwidth (zero `16`-wide MMA zero-padding!).
    - `cnt in [2..8]` and `cnt in [9..16]`: compact active-token gathers (`cnt` columns instead of `16`, `1` `m16n8k16` column half when `cnt <= 8`) with `uint4`/`ulonglong2` coalesced weight loads, exact `decode8_to_h2`, and post-MMA FP32 scale.
  - **True Async `i9 AVX-512` `B*=2` + Multi-Slot `stream_dma_` Overlap:** Offload `cnt < 2` cold experts to lock-free spin-hybrid 8-core `AVX-512` workers asynchronously overlapped while GPU executes bucketed `hot` + double-buffered async `gcold` (and cap overflow serial stalls cleanly using double-buffered `d_cold_exp_ring`), eliminating the `150 ms/step` sync cold bottleneck.
- **NVML & Roofline Contract:** Record live `D2D` `cudaMemcpy` ceiling (`GB/s`), `NVML 100 Hz` (`avg_power_w`, `peak_power_w`, `energy_wh`, `j_per_tok`, `tok_per_j`, `peak_temp_c`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED` provenance tag, and active-byte roofline utilization.
