# Track S185 (`EXP-Q83`) — `Silqing`: Bare-Metal `sm_86` + `AVX-512 B*=2` Form B Fusion Architecture for `Inkling-2-Mini`

- **Track / Queue / Preregistration:** `TRACK-S185` / `EXP-Q83` / [`PREREG_W22_SILQING_FORMB.json`](PREREG_W22_SILQING_FORMB.json)
- **Milestone:** **Milestone 5 (`Silqing`)** — Anchor-Free Bare-Metal C++20/CUDA `sm_86` + Intel `i9-11900H AVX-512` (`B*=2`) End-to-End Engine for [`thinkingmachines/Inkling-2-Mini`](https://huggingface.co/thinkingmachines/Inkling-2-Mini)
- **Public Target Repositories:**
  - **Standalone Engine Repo:** `Moissanite-Labs/silqing` (`https://github.com/Moissanite-Labs/silqing`)
  - **Hugging Face `SiliQuant Flagships` Target:** `ahrazzle/Silqing` (`collection_slug = ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`, staged outside `expedition/` at `$HOME/hf-releases/staging-silqing/`)
- **Governance & Provenance:** `WEIGHTS = 0` inside `expedition/`, `$HOME`-only paths (`0` host-user path leaks), `0` bare `assert`s, `upload_authorized = false`, `no_claude_on_rl_or_inference = true`, `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `aletheia 2.1.0 audit-check --safety-scan --strict-ancestors PASS`.

---

## 1. Root-Cause Diagnosis of Form A (`S183c`) & Design Contract

`Track S183c` (`EXP-Q82`) proved exact `Inkling2Loop` zero-drift gauges (`fp32_gauge_max_abs_err = 1.073e-6`), zero-syndrome `24L` streaming `A_16 Block-H4` quantization (`peak_rss = 3.5844 GiB`, `0` SECDED errors across `1,592,579,232` blocks, `10.8829 GiB` `SiliNative` text wire), `94.00%` route chatter reduction under `HYST_2`, and `1.1858x` `L0..5` hoist speedup with `0.0` drift. Simultaneously, `S183c` exposed three hard structural walls inherent to a standard-stack Python/PyTorch/Triton (`Form A`) runtime:

1. **Throughput & Energy Wall (`2.71 tok/s`, `24.69 J/tok`):** Executing `384` routed expert matmuls per token (`48` logical layers $\times$ `top-8`) through PyTorch eager dispatch, synchronous `.to(device)` cold slice transfers, and Triton `unpack_a16_tensor` full-matrix `BF16` materialization spent `368.99 ms/tok` at `66.92 W` (`24.693 J/tok`, `0.0405 tok/J`) for `K=3` (`2.323 tok/s`, `29.320 J/tok` for `K=4`).
2. **Form A VRAM & Metadata Wall (`6.8965 GiB` allocated / `7.4395 GiB` reserved):** Archival `siliquant-hf-v1` (`qquot + qham11 + scales_fp16_bits + qov_*` CSR at `~3.84 bpw`) plus PyTorch/Triton runtime overhead capped VRAM cache at `1,329 / 3,072` experts (`80.27%` hit rate) while exceeding a tight `<= 6.2 GiB` GPU footprint.
3. **Period-2 `[6..17]` Loop Oscillation Wall (`K=3/4/5`):** `S183c` refuted single-layer `L17` `FP-Solve` (`alpha = 0.0`, `0` ES updates within `900s` wall budget) and measured an un-damped **period-2 `90°` orbit oscillation across all `12` looped layers `L6..17`**:
   - `K=3` (`48L`): `CD_hold = 1.2564` (`0.25`), `GSM_hold = 1.0858` (`0.50`), `WT2_test = 2.4382`.
   - `K=4` (`60L`): `CD_hold = 1.4903` (`0.00`), `GSM_hold = 1.2832` (`0.25`), `WT2_test = 2.8860` (`L17` Pass `2 -> 3` cosine collapses to **`-0.000769`**, `max_rho_hat = 5.584008`, `max_step_ratio = 1.312843`, `g3_noise_bound = 37.7652`).
   - `K=5` (`72L`): `CD_hold = 1.3508` (`0.00`), `GSM_hold = 1.1632` (`0.50`), `WT2_test = 2.8127` (`exit_cos[3] = 0.9772`).

**`Silqing` (`Track S185` / Form B) Solution Contract:** Drop **100% of Python, PyTorch, `transformers`, Triton, `cuBLAS`, and `siliquant-hf-v1` CSR anchors** at decode runtime. Port `SiliGemma 1.0` (`Track S184b`)’s proven `33`-kernel zero-spill `sm_86` silicon engine (`<= 48` regs, `0 B` spill, `0` SASS `LDL`/`STL`, `6.5e-5` `dp4a22` parity, `0`-ULP `tree_reduce`, `SECDED+IRIS`, hoisted `256 B` Woodbury) directly to `Inkling2Loop`, pair it with asynchronous `i9-11900H AVX-512` (`B^* = 2`) cold-expert execution + `P223a` router prefetch + `P223c` 1-pass frame collapse, and apply Cayley-orthogonalized / damped full-orbit `[6..17]` controller surgery with `RiccatiDecoupling` ($\hat{\rho} < 0.618$) and adaptive per-token halting $K(t) \in \{1, 2, 3, 4, 5\}$ — lifting decode throughput from **`2.71 tok/s` (`24.69 J/tok`) to `40–80+ tok/s` (`~1.0–1.8 J/tok`)** on the `8 GiB` RTX 3080 + `31.03 GiB` RAM laptop host.

---

## 2. Exact `Inkling-2-Mini` Operator Graph & Key Schema Reconciliation

Verified directly against `thinkingmachines/Inkling-2-Mini` (`model-00001-of-00001.safetensors`, `1,244` tensors, `19,525,870,752 B` payload, snapshot `c9d02830`) and `transformers 5.24.0` (`modeling_inkling2_loop.py`), excluding the `318,256,128`-param `vision` tower and external `mtp.safetensors` (`text_only_unpadded = 26,068,159,488` params; `26,072,716,032` ckpt w/ padded `lm_head` + router biases):

| Operator / Submodule | Exact Shape & Native Precision | Raw Ckpt Key (`model.llm.*`) vs `transformers` (`model.language_model.*`) | Bare-Metal `Silqing` Form B Implementation |
|---|---|---|---|
| **Token Embedding** | `[201024, 2304]` `BF16` + `embed_norm [2304]` | `embed.weight` / `embed_tokens.weight` | **Pinned Host RAM** (`883.4 MiB`); `4,608 B/tok` async DMA $\to$ `embed_norm` (`eps=1e-6`, no `sqrt(D)` scale) |
| **Block AttnRes (`attn_res`)** | `56` `F32 [2304]` queries (`L0` has no attn query; full `L5,11,17,23` have `3` queries `q,k,v`) | `attn_res.{attn,mlp}_queries.{i}`, `output_query` / `attention_input.query`, `mlp_input.query`, `final_input.query` | **Static `P7` Ring** (`<= 8` block slots, `0` dynamic `torch.cat`): unweighted `RMSNorm` + `FP32` dot-product softmax (`1/sqrt(2304)`) |
| **Attention Projections (`24L`)** | `wq_du, gate_attn [3072,2304]`, `wk_dv, wv_dv [1024,2304]`, `wr_du [384,2304]`, `wo_ud [2304,3072]` | `layers.{l}.attn.*` / `layers.{l}.self_attn.{q,k,v,o}_proj.*`, `relative_position_bias.linear` | **`4.500 bpw` `g=32` `A_16 Block-H4` (`18 B/32w`)** for all projections except `[6..17]` `wo_ud` (kept **`BF16`** in `168` loop set) |
| **Short Causal Conv (`sconv`, `k=4`)** | Static `k/v` on `20` sliding layers; dynamic `static_w [4,1024] + weight_proj [32,2304]` on `{5,11,17,23}`; `post_{attn,mlp}_sconv` `[2304,1,4]` on `24L` | `attn.{k,v}_sconv.*`, `{attn,mlp}_sconv.weight` / `sconv.*`, `post_*_convolution.conv1d` | **Static `P5` Ring** (`k-1=3` `FP32` slots per logical layer, `3.83 MB` total); fused residual scale $1/\sqrt{5}$ (static) and $1/\sqrt{9}$ (dynamic) |
| **Norm / Clip / LogScale / Bias / Sink** | `Q,K` `L2Clip(22.6274)`; `V` unweighted `RMSNorm`; `LogScale(n_floor=8192, alpha=0.1)` on `{5,11,17,23}`; `rel_bias` `L2Clip(8.0)` + `proj [16,1024]`; `attn_sink_proj [24,2304]` | `q_l2_clip.scale`, `rel_l2_clip.scale`, `rel_logits_proj.proj`, `attn_sink_proj.weight` | **Exact `FP32` Kernel Parity:** `24Q / 8KV` (`d_h=128`), sliding `W=1024`, zero-RoPE `rel_bias` lookup, `cat([logits, sink])` online softmax |
| **Cross-Pass Loop Core (`L6..L17`)** | `48` `F32 [12,4,2304]` `message_input` queries + `48` rank-64 `tanh` gates (`144` `BF16` tensors) + `12` `wo_ud` + `12` `mlp.gate` = **`168` `BF16` tensors** | `message_input.query`, `layers.{6..17}.controllers.{attn,k,v,mlp}.{down,forget,gain}_weight` / `{q,k,v,mlp}_message_gate.*` | **100% Unquantized `BF16/F32` Pinned VRAM** (`222.75 MiB` for `168` tensors, $\eta_{\mathrm{Voronoi}} \equiv 0$); `P223c` 1-pass `(H_pre, B_pre)` + `(prev_h, prev_b)` collapse |
| **Sparse MoE (`24L x 128E`, `top-8`)** | Router `[128,2304]` + `F32` bias (`route_scale=8.0`); Experts `w13 [2304,2304]` (`gate+up`), `w2 [2304,1152]` (`SoftcappedSwiGLU(4.0, 25.0)`) | `mlp.gate.{weight,bias}`, `mlp.experts.{w13,w2}_*` (`L0..19` `NVFP4`, `L20..23` `MXFP8`) | **`L0..19`:** `A_16 Block-H4` `3.0/3.125 bpw` (`g=128`); **`L20..23`:** `SiliGemma` `4.500 bpw` `g=32` (`18 B/32w`); **`HYST_2`** hot VRAM + **`AVX-512` `B*=2`** cold RAM |
| **Unembedding (`lm_head`)** | `[200058, 2304]` un-tied (`ckpt [201024, 2304]`), `final_logit_softcapping = 30.0` | `lm_head.weight` (`out.weight`), `norm.weight` | **`4.500 bpw` `g=32` `A_16 Block-H4`** (`259.28 MB` pinned VRAM) + `30.0 * tanh(x/30.0)` + 2-stage parallel argmax |

---

## 3. Zero-Anchor `.slqi` Wire & Static Heterogeneous Arena (`<= 6.2 GiB` VRAM + `~4.5 GiB` Pinned RAM)

### 3.1 Binary `.slqi` (`slqi-v1`) Format & `0`-Table Wire Variants
Unlike `Form A` (`siliquant-hf-v1`), `.slqi` stores zero `qham11` codebook lookup tables, zero CSR overflow buffers (`qov_*`), and zero Python pickle/JSON metadata in the hot path. Every `16`-weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$ embeds its `[16, 11, 4]` Extended Hamming `SECDED` parity directly in the LSB plane (`y_i & 1`) verified inline by `1-LOP3 + 5-POPC` (`sm_86`) and `vpopcntq` (`AVX-512`):

1. **Precision Tiering (`L0..19` `3.0/3.125 bpw` vs `L20..23` + `Attn` + `lm_head` `4.500 bpw`):**
   - **High-Precision Subsystems (`4.500 bpw`, `g=32`, `18 B / 32 w = 9/16 B/w` — Bit-Identical to `SiliGemma 1.0`):** Quantizable `attn` (`559,153,152` params outside `[6..17]` `wo_ud`), `lm_head` (`460,933,632` params), and all `512` `L20..23` exit experts (`4,076,863,488` params, guarding `G_3` loop-exit noise amplification). Each `32`-weight group is `16 B` (`uint4` two's-complement nibbles `[-8, 7]`) + `2 B` IEEE `FP16` scale (`4,478,976 B` = `4.271 MiB` per `L20..23` expert).
   - **Bulk MoE Tier (`L0..19`, `2,560` experts, `20,384,317,440` params, `g=128` `Block-H4`):**
     - **`SLQI_Exit45_Packed` (`48 B / 128 w` canonical `3.0 bpw` wire):** `2,985,984 B` (`2.848 MiB`) per expert, matching `S183c` exact wire totals: **`10,759,099,296 B` (`10.0202 GiB`) compute wire**, **`11,685,422,496 B` (`10.8829 GiB`) total text wire** (`10.0573 GiB` in uniform `3.0 bpw` `H1` baseline).
     - **`SLQI_v1_ZeroTable_SoA` (explicit out-of-band `2 B` `FP16` scale per `128 w` group, `50 B / 128 w = 3.125 bpw`):** `48 B` packed `3`-bit `A_16` codewords (`3` coalesced `uint4` loads/group) + `2 B` `__half` scale = `3,110,400 B` (`2.966 MiB`) per `L0..19` expert, giving **`11,077,604,256 B` (`10.3168 GiB`) compute wire** and **`12,003,927,456 B` (`11.1795 GiB`) total text wire** with **zero** table-lookup overhead.
   - **Unquantized `168` Loop Tensors + Small Backbone:** `168` `[6..17]` `BF16` tensors (`116,785,152` params = `233,570,304 B = 222.75 MiB`) + small backbone (`78,076,416 B = 74.46 MiB` `BF16/F32`) = `311,646,720 B` (`297.21 MiB`), `100%` pinned in VRAM ($\eta_{\mathrm{Voronoi}} \equiv 0$).

2. **Exact `.slqi` Header & Static Arena (`silqing_arena.hpp`, `0 B` Dynamic Alloc Post-Boot):**
   - `SilqiHeader` (`128 B`, magic `0x534C5149` `"SLQI"`, version `1`, model geometry, `SLQI_CRC32` + `SECDED` metadata, `bos_token_id` / `eos_token_id` policy flags); `SilqiLayerDesc` (`24 x 128 B = 3,072 B`); `SilqiLinearDesc` (`32 B`); `SilqiExpertSlotDesc` (`3,072 x 32 B = 98,304 B`, hot/cold residency bit + slot index + `HYST_2` telemetry); `HoloSphereRazorCanary64` (`64 B`).
   - **GPU Static Arena (`<= 6.2 GiB = 6,657,199,308 B` Total VRAM Ceiling):**

| Arena Partition | Exact Bytes (`T=4096, K=3` / `T=1024, K=3`) | Residency & Role |
|---|---:|---|
| **`P0`–`P3` Shared Backbone (`attn` + `168` `BF16` + `small` + `lm_head`)** | `821,744,544 B` (`783.68 MiB`) | `100%` pinned GPU VRAM (`0` swaps ever) |
| **`P4` `HYST_2` Hot Expert Bank (`~1,705–1,869` slots, canonical `~1,850` @ `T=1024`/collapsed KV)** | `5,446,459,392 B` (`5.072 GiB`, `SLQI_v1_SoA`) – `5,461,327,872 B` (`5.086 GiB`, `Exit45`) | `3x` loop-weighted `[6..17]` residency (`110–116/128` loop, `37–38/128` prefix/`L18..19`, `24–25/128` `L20..23`) |
| **`P5` Static `48`-Layer `BF16` KV + `4`-Conv Ring** | `305,823,744 B` (`291.66 MiB` @ `T=4096`) / `205,160,448 B` (`195.66 MiB` @ `T=1024`) | Static circular buffers (`40` sliding `W=1024` + `8` full + `48 x 4` `FP32` `sconv` rings; `155.8 MiB` in 1-pass collapsed KV mode) |
| **`P7` Static Scratch + Double-Buffered Cold IO + `block_states` Ring** | `25,165,824 B` (`24.00 MiB`) | Overlays `d_logits`, `d_xhm/d_xlo` (`dp4a22`), `d_xhi_T/d_xlo_T` (`mma`), `2x` async cold-expert output slots, `8`-slot `block_states`, `d_can` (`64 B`) |
| **CUDA Driver Context Margin** | `~267,386,880 B` (`~255 MiB`) | Observed `sm_86` runtime context overhead (accounted inside strict `nvidia-smi <= 6.2 GiB` cap) |
| **Total GPU VRAM (`nvidia-smi` / Arena)** | **`<= 6.200 GiB` (`6,657,199,308 B`)** | **`0 B` dynamic `cudaMalloc` / `malloc` after boot (`1,000+` steps)** |
| **Pinned Host RAM (`cudaHostAlloc` / `mlock`)** | **`4.13–4.54 GiB` cold experts + `883.4 MiB` `embed` = `5.03–5.40 GiB`** | `~1,222–1,367` cold experts pinned in `31.03 GiB` RAM (`0` NVMe paging during decode) |

3. **`HYST_2` (`3x` Loop-Weighted) + Heterogeneous `i9 AVX-512 B*=2` Cold Execution:**
   - **`HYST_2` Policy (`Track S173`):** Two-threshold hysteresis (`theta_hi_ratio = 1.25`, `MIN_ONTIME = 4` decode steps), EMA decay (`0.95`), **`3x` pass-multiplicity utility scaling on `L6..17`**, and Kirchhoff conservation (`B_ext^T I_ext = 0`: `1` swap-in = `1` eviction). Achieves **`91.52%–92.44%` weighted Zipf-1 hit (`> 88%` gate)** and **`~94%` route chatter reduction vs LRU** (`S183c` live measured `0.940039`).
   - **Exact `Track S174` Crossover $B^* = 2$ (`L0..19` `3.0 bpw`) / $B^* = 3$ (`L20..23` `4.5 bpw`):**
     - At **$B = 1$ Decode ($B < B^*$):** Shipping one `3.0 bpw` expert (`2.986 MB`) across `16 GB/s` PCIe Gen4 + GPU read takes `~195 us` (`978285 / 570688 = 1.714` ratio vs CPU `~114 us` at `70 Gw/s` `AVX-512` and returns only `4,608 B` `[2304 x fp16]` or `9,216 B` `[2304 x fp32]` — **`324x–648x` less PCIe traffic**!). Cold experts run directly in-place on `8C/16T` `i9-11900H` `AVX-512` (`vpermb` + `vpopcntq` 5-bit `SECDED` + `vpdpbusd` VNNI, `64 B` cache-line read-shared proximity fusion from `SiliKernels` `s71_proximity_bench.c`), overlapped asynchronously with GPU hot-expert `dp4a22` execution via `2x` pinned host-device lockstep ring slots (`cudaHostAllocMapped` / `cudaMemcpyAsync` on secondary stream `st_cold`).
     - At **Prefill $B \ge B^*$ ($B = 16$):** Batched cold experts amortize PCIe DMA over $B$ tokens and stream into a static `P7` staging buffer for GPU `gemm_b16_mma_fast_sm86`.

---

## 4. Direct Port of `SiliGemma 1.0` (`S184b`) `33`-Kernel `sm_86` Engine + `P223a`/`P223c` Extensions

`Silqing` imports the exact **`33` compiled kernel instantiations** verified in `SiliGemma 1.0` (`Track S184b`: `<= 48` registers, `0 B` stack, `0 B` spill, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce_128_sm86`, `6.509e-5` `dp4a22` / `1.125e-4` `mma` logit parity, `3/3` SEC, `3/3` DED `SafeHalt`, `1/1` `IRIS` Trojan trap, `1.89%` hoisted `256 B` Woodbury overhead) and specializes them to `Inkling2Loop`:

| Kernel Family (`SiliGemma 1.0` `33` Proven + `Silqing` `Inkling2Loop` Extensions) | Exact Role in `Silqing` (`sm_86` + `AVX-512`) | Silicon Invariant |
|---|---|---|
| **1–9. Exact `SiliGemma` `dp4a22` & `mma.m16n8k16` Core (`16` insts)** (`gemv_b1_dp4a22_sm86<{4,16},{1,4}>`, `gemv_b1_dp4a22_2row_sk_sm86<8,{1,8}>`, `gemv_b1_qkv_fused_sm86`, `gemm_b16_mma_fast_sm86<{1,4}>`, `gemm_b16_mma_64x16_sm86`, `lm_head_b1_bf16_uint4_sm86`, `lm_head_b16_bf16_mma_sm86`, `embed_lookup_{bf16,g32}_sm86`) | `24L` `attn` (`wq_du, wk_dv, wv_dv, wr_du, gate_attn, wo_ud[L0..5,18..23]`), `L20..23` `4.5 bpw` hot experts, `lm_head` (`200058 x 2304`, `softcap=30.0`), and `BF16` `[6..17]` `wo_ud` coalesced `uint4` GEMV/MMA | `<= 48` regs, `0 B` spill, `0` `LDL`/`STL`, inline `1-LOP3 + 5-POPC` `SECDED` |
| **10–15. Canonical Norm, Quant22 & Argmax (`10` insts)** (`tree_reduce_probe_sm86`, `stageA_norm_res_sm86`, `stageB_parallel_h4_q22_sm86`, `fused_norm_1024_smem_h4_q22_sm86`, `fused_norm_b16_h4_fp16split_sm86`, `parallel_argmax_stage{1,2}_sm86`, `iris_canary_finalize_sm86`, `ple_async_dma_touch_sm86`) | `0`-ULP `RMSNorm`, parallel `H_4 + quant22` (`±2,064,384` 3-limb radix-128), FP16/BF16-pair split (`B=16`), 2-stage parallel argmax, async DMA overlap, `IRIS` canary finalize | `0`-ULP vs `canonical_tree_reduce_128_cpu`, `30 kHz` `SafeHalt` |
| **16–19. Hoisted Woodbury & Loop Control (`4` insts)** (`woodbury_inv8_sm86`, `cayley_woodbury_apply_sm86`, `u4_loop_proj_r16_sm86`, `u4_loop_apply_r16_sm86`) | Precomputes `256 B` `c_wb_inv_256b` (`8x8` Cayley–Woodbury inverse) once per ES/init; executes orthogonal `Q_l` retraction (`1.89%` overhead) + rank-`64` `tanh` loop gates (`L6..17`) | `wb_err <= 1.2e-7`, `norm_drift <= 2.3e-9`, `<= 44` regs |
| **20. `SiliGemma` Attention & PLE (`3` insts ported/repurposed)** (`qkv_norm_rope_kv_write_sm86`, `attention_kv_split_sm86<{1,6}>`, `attention_merge_h4_q22_fast_sm86<6>`) | Replaced RoPE with `Inkling2Loop` **`L2Clip(22.6274)` + `LogScale` + static/dynamic `sconv(k=4)`** + `rel_bias` (`d_rel=16, clip=8.0`) + `attn_sink` softmax + `sigmoid(gate_attn)` | `0` barriers in `t`-loop, exact `FP32` KV/softmax parity |
| **21. `Inkling2Loop` `g=128` `3.0/3.125 bpw` MoE + `SoftcappedSwiGLU` Extensions** (`gemv_b1_a16_3bpw_dp4a22_sm86`, `gemv_b1_softcapped_swiglu_h4_q22_sm86`, `moe_router_topk8_prefetch_sm86`, `sconv_k4_fused_sm86`, `attn_res_and_msg_gate_sm86`) | Executes `L0..19` hot experts directly from `48 B/50 B` packed tiles (`0` full-matrix unpack!), evaluates `SoftcappedSwiGLU(4.0, 25.0)` fused with `H_4+quant22`, computes `attn_res` / `message_input` / `controllers` over `P7` static slots | `<= 48` regs, `0 B` spill, bit-identical `SoftcappedSwiGLU` & `attn_res` |
| **22. `P223a` (`tensorbend-predictor`) Pre-Gate Router Prefetcher** | `2`-layer MLP predictor (`[2304 -> 128 -> 128]`, `< 1.2 MiB` across `24L`) launched immediately after `attn_res` / `self_attn` to identify likely top-`8` cold RAM experts **prior to `mlp.gate`**, signaling `i9 AVX-512` worker threads (`condvar`/futex on pinned `P7` ring) to prefetch cold expert rows into L2/L3 & start VNNI execution in parallel with GPU attention + hot experts | `>= 85%` cold-index recall, hides `>= 65%` of CPU cold latency |
| **23. `P223c` (`zed`) 1-Pass `(H_pre, B_pre)` Loop-Window Collapse & `Refusal::Work`** | Statically aliases `pre_loop_hidden_states` / `pre_loop_block_states` (`1` buffer) + `(prev_h, prev_block_states)` (`1` ping-pong slot, `<= 4` block entries), enforces Zed's count-fixed canonical reduction tree (`0`-ULP across `sm_86` and `AVX-512`), and implements `Refusal::Work` fail-closed timeout/DED abort inside the `33,333 ns` PLC `ScanCycle` envelope | `0 B` dynamic alloc across `K=1..5`, `0`-ULP cross-ISA parity |

---

## 5. Architectural Surgery on Period-2 (`K=3/4/5`) `[6..17]` Loop Oscillation

To eliminate `Inkling-2-Mini`'s `K=4` (`90°`, `cos = -0.000769`, $\hat{\rho} = 5.584$) orbit instability cleanly while scaling test-time reasoning depth (`K = 1..5`):

1. **Full-Orbit `[6..17]` `BF16` Calibration (`168` Tensors, `0` of `24.46B` Bulk Experts Modified, `0 B` Backprop):**
   - Hoists frozen `embed + L0..5` once per calibration batch (`12.5%` logical / `25%` physical skip, lifting rollout VRAM residency to `~83–88%`).
   - Optimizes strictly the `168` unquantized `BF16` loop-core tensors (`116,785,152` params, $\eta_{\mathrm{Voronoi}} \equiv 0$) via `LOO-ROLL` + `Plastic_PhiD_QMC` ($\phi_{64}^{65} = \phi_{64} + 1$ on rank-64 `controllers.*`) + `D_4` 24-cell (`12` antipodal pairs on rank-4 factors of `wo_ud`/`mlp.gate`) + `FT_PIWL` conditional anti-windup + `S97` Householder QR exact-nullspace projection (`keep_leak_rel <= 1e-6`) anchoring the `K = 1..3` baseline manifold.
2. **Cayley-Orthogonalized & Pass-Damped `[6..17]` Controller Recurrence:**
   - Applies a norm-preserving hoisted rank-8 **Cayley–Woodbury cross-pass state rotation** $Q_\ell = I - \alpha_\ell U_\ell M_\ell^{-1} V_\ell^\top$ ($M_\ell \in \mathbb{R}^{8\times 8}$ hoisted in `__constant__` `c_wb_inv_256b`, $\|Q_\ell x\|_2 = \|x\|_2$ to `~2.3e-9`) coupled with **pass-damped Euler carry** (`P216` / `S164` `DualAxisCarry`):
     $$h_{\ell,\mathrm{rec}}^{(p)} = \bigl(1 - \beta_p\bigr) h_{\ell}^{(p)} + \beta_p \, Q_\ell \mathcal{M}_{\mathrm{gate},\ell}\bigl(h_{\ell}^{(p)}, m_{\ell}^{(p)}\bigr), \qquad \beta_p = \begin{cases} 1 & p \le 3 \;\text{(exact base match when } \alpha_\ell=0\text{)}, \\ \beta_{\min} + (1 - \beta_{\min})\gamma_{\mathrm{damp}}^{p-3} & p \ge 4,\;\beta_{\min} = \tfrac{11}{20},\; \gamma_{\mathrm{damp}} \in (0, 1). \end{cases}$$
   - Eliminates the `L17` / `[6..17]` Pass-`3 -> 4` radial overshoot and `90°` sign-flip oscillation without modifying any quantized expert weights.
3. **`RiccatiDecoupling` Contraction ($\hat{\rho} < 0.618$) & Adaptive Per-Token Halting $K(t) \in \{1..5\}$:**
   - Inside the `L17` loop-exit epilogue (`0 B` spill, canonical `tree_reduce_128_sm86`), evaluate per-token contraction proxy $\hat{\rho}_p(t) = \|\Delta h^{(p)}(t)\|_2 / \|\Delta h^{(p-1)}(t)\|_2$, step ratio $s_p(t) = \|\Delta h^{(p)}(t)\|_2 / \|h^{(p-1)}(t)\|_2$, and exit cosine $\cos(h^{(p-1)}(t), h^{(p)}(t))$.
   - **Adaptive Halting Rule $K(t) \in \{1, 2, 3, 4, 5\}$:** After pass $p \ge 1$, halt token $t$ early if:
     - ($p \ge 2$ and $s_p(t) < \tau_{\mathrm{halt}}$ and $\hat{\rho}_p(t) < \rho_* = 0.618034$ and $\cos_p(t) \ge 0.92$), OR
     - ($p = 1$ optional fast exit when top-1/top-2 router & partial-exit logit margin exceeds $\tau_{\mathrm{easy}}$), OR
     - fail-closed safety halt at $p = K_{\max} = 5$ (forcing `Refusal::Work` fallback to pass $p_{\min\text{-}s}$ if $\hat{\rho}_p \ge 1.0$).

---

## 6. Exact Hardware, PCIe, `AVX-512`, Throughput & NVML Energy Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

Measured host silicon: `NVIDIA GeForce RTX 3080 Laptop GPU` (`8,192 MiB`, `sm_86`, `357.78 GB/s` live D2D `cudaMemcpy`, `80 W` TDP; `S184b` live `dp4a22` `B=1` achieved `173.12–206.99 GB/s`) + `Intel Core i9-11900H` (`8C/16T`, `AVX-512F/VBMI/VNNI/VPOPCNTDQ`, `24 MiB L3`, `70–146.89 Gw/s` `SiliKernels`, `31.03 GiB` RAM, PCIe `max 16.0 GT/s`, `16 GB/s` nominal DMA).

| Execution Regime (`Inkling-2-Mini` Form B) | Active GPU Bytes / Tok | Cold `AVX-512` Ops / Tok (`92.3%` Hot) | Modeled Decode `tok/s` (`173 -> 233 GB/s` Overlap) | Modeled `J/tok` @ `80 W` GPU (`tok/J`) | Speedup vs Form A (`2.71 tok/s`) |
|---|---:|---:|---:|---:|---:|
| **Form A (`S183c` Live Baseline, `K=3`)** | PyTorch/Triton (`80.3%` hit) | Synchronous GPU unpack | **`2.71 tok/s`** *(measured)* | **`24.693 J/tok`** (`0.0405 tok/J`) | `1.00x` |
| **`Silqing` `B=1, K=1` (`24L`)** | `1,316.9 MB` | `14.8` cold (`1.68 ms` @ `70 Gw/s`) | **`124.6 – 170.2 tok/s`** (`107.7` serial) | **`0.47 – 0.64 J/tok`** (`1.56–2.13 tok/J`) | `46.0x – 62.8x` |
| **`Silqing` `B=1, K=2` (`36L`)** | `1,913.1 MB` | `22.2` cold (`2.52 ms` @ `70 Gw/s`) | **`85.6 – 117.0 tok/s`** (`73.7` serial) | **`0.68 – 0.93 J/tok`** (`1.07–1.46 tok/J`) | `31.6x – 43.2x` |
| **`Silqing` `B=1, K=3` (`48L` Full Depth)** | `2,509.2 MB` | `29.6` cold (`3.36 ms` @ `70 Gw/s`) | **`65.2 – 89.1 tok/s`** (`51.4–56.0` serial) | **`0.90 – 1.23 J/tok`** (`0.81–1.11 tok/J`) | **`24.1x – 32.9x`** |
| **`Silqing` `B=1`, Adaptive $K(t)$ ($\bar{K} \approx 2.2$)** | `~2,032 MB` avg | `~23.7` cold avg | **`~78 – 108 tok/s`** | **`~0.74 – 1.03 J/tok`** | **`28.8x – 39.9x`** |
| **`Silqing` `B=1, K=4` / `K=5` (`60L`/`72L`)** | `3,105 / 3,702 MB` | `37.0 / 44.4` cold | **`52.7–72.0` (`K=4`) / `44.2–60.4` (`K=5`)** | **`1.11–1.52` / `1.32–1.81 J/tok`** | `16.3x – 26.6x` |
| **`Silqing` `B=16` (`mma.m16n8k16`, $B \ge B^*=2$)** | Batched Tensor Core + PCIe | GPU PCIe batched (`B >= 2`) | **`220 – 450+ tok/s`** (`K=3 .. K=1`) | **`0.18 – 0.36 J/tok`** | `81x – 166x` |

> *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

---

## 7. Falsifiable Stage-1/Stage-2 Kill Gates (`KG-SQB1..KG-SQB4`)

1. **`KG-SQB1` (Zero-Anchor `.slqi` Wire, `<= 6.2 GiB` Static Heterogeneous Arena, `0` SECDED, & Logit Parity):**
   - Bare-metal binary links `0` Python/PyTorch/`transformers`/`cuBLAS`/CSR anchors (`WEIGHTS=0` in `expedition/`); `.slqi` preserves `168` `BF16` loop tensors, `L20..23` + `attn` + `lm_head` at `4.5 bpw` `g=32`, and `L0..19` at `3.0/3.125 bpw` (`10.02–11.18 GiB` total wire); `0` `[16,11,4]` `SECDED` syndrome errors and `0` OOB groups; total GPU VRAM **`<= 6.2 GiB`** with **`0 B` dynamic VRAM/heap allocation** over `1,000` steps; fail-closed EOS/chat-template/BOS guard; `B=1 dp4a22` & `B=16 mma` max logit error **`<= 1.0e-3`** (`cos >= 0.99999`) vs `FP32` `Inkling2Loop` and `P223c` 1-pass collapse parity `<= 1e-5` (`FAIL` $\implies$ `KILL_FALSIFIED`).
2. **`KG-SQB2` (`SiliGemma` `33`-Kernel `sm_86` Port, `HYST_2`, `AVX-512 B*=2`, & `P223a` Prefetch):**
   - `100%` of compiled `sm_86` kernels satisfy `<= 48` registers, `0 B` stack/spill, `0` SASS `LDL`/`STL`; `0`-ULP `tree_reduce_128_sm86`; `3/3` SEC + `3/3` DED `SafeHalt` + `1/1` `IRIS` trap (`0` uninjected DED); hoisted `256 B` Woodbury `wb_err <= 1e-6`, `norm_drift <= 1e-6`, overhead `<= 5.0%`; `HYST_2` (`3x` loop weight, `MIN_ONTIME=4`) achieves **`> 88.0%` hit rate**, **`>= 90%` chatter cut vs LRU**, `0` Kirchhoff violations across `~1,718–1,850` VRAM slots + `~4.13–4.54 GiB` Host-RAM cold bank; `AVX-512` `B=1` cold GEMV matches GPU `<= 1e-4` and `P223a` router prefetch hides cold latency (`>= 85%` recall, stall `<= 35%` of serial cold time; `B >= B^* = 2` routes to GPU MMA) (`FAIL` $\implies$ `KILL_FALSIFIED`).
3. **`KG-SQB3` (Full-Orbit `[6..17]` Period-2 Surgery, `RiccatiDecoupling` $\hat{\rho} < 0.618$, & Adaptive Halting $K(t)$):**
   - `0` of `24.46B` experts modified (`0 B` backprop); `S97` QR exact-nullspace passes `1..3` anchor leak `<= 1e-6`; Cayley-orthogonalized / pass-damped full-orbit `[6..17]` recurrence eliminates `S183c`'s `K=4` `90°` (`cos=-0.000769`, `rho=5.584`) oscillation across `K = 3, 4, 5` with **`max_rho_hat < 0.618034`**, `max_step_ratio < 1.5`, `min_exit_cos >= 0.75` (`L17` `K=4` `>= 0.85`); `K=4` held-out NLL strictly improves vs `S183c` (`CD < 1.490`, `GSM < 1.283`, `WT2 < 2.886`) with `K=3` `WT2_test` drift `<= +0.02` nats; adaptive halting $K(t) \in \{1..5\}$ achieves mean $\bar{K} \le 2.4$ at `<= +0.02` nats drift vs fixed `K=3` (`FAIL` $\implies$ `KILL_FALSIFIED`).
4. **`KG-SQB4` (Live RTX 3080 + `AVX-512` Throughput, NVML Energy, & Packaging Governance):**
   - Under `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + `100 Hz` NVML (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`): `B=1 K=3 >= 45.0 tok/s` (`>= 16.6x` vs Form A `2.71`), `B=1` Adaptive $K(t)$ `>= 65.0 tok/s`, `B=1 K=1 >= 100.0 tok/s`, `B=16 K=3 >= 220 tok/s`, `K=3` GPU energy **`<= 2.5 J/tok`** (`>= 10x` reduction vs `24.69 J/tok`); standalone repo `Moissanite-Labs/silqing` & HF bundle `$HOME/hf-releases/staging-silqing/` (`ahrazzle/Silqing`, `upload_authorized=false`) pass `aletheia 2.1.0 audit-check --safety-scan --strict-ancestors` (`0` host leaks, `WEIGHTS=0` in `expedition/`) (`FAIL` $\implies$ `KILL_FALSIFIED`).
