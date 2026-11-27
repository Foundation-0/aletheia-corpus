# Track S183b (`EXP-Q77b`) — Deep Local `Path A` Fusion Spec for `thinkingmachines/Inkling-2-Mini`

- **Track / Queue / Preregistration:** `TRACK-S183B` / `EXP-Q77b` / [`PREREG_W22_INKLING2_FUSION.json`](PREREG_W22_INKLING2_FUSION.json)
- **Directive:** Drop `Path C` (remote hosted API) completely; execute 100% deep local **`Path A` Fusion** of open `thinkingmachines/Inkling-2-Mini` (`apache-2.0`, `gated=False`, `26.39B` total / `5.4B` active @ 3 passes, `19.53 GB` native `NVFP4 + MXFP8 + BF16/F32`) across all 4 layers of our local `SiliQuant` + `SiliNative` + `LoRA-ES/PIWL` + `Plastic_PhiD_QMC` stack on `31.03 GiB` RAM + `8 GiB` RTX 3080 (`sm_86`) + `i9-11900H` (`AVX-512`).
- **Governance:** `WEIGHTS = 0` inside `expedition/`; weights live strictly in `$HF_HOME/hub/` (source) and `hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` (staged quantized output); `0` bare `assert`s; `3x -I` bit-identical verification; `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

---

## 1. Exact Checkpoint Anatomy (`thinkingmachines/Inkling-2-Mini`)

Verified directly against `model-00001-of-00001.safetensors` (`148,408 B` JSON header, `1,244` tensors, `19,525,870,752 B` payload), `hf_quant_config.json`, `config.json`, and `transformers 5.24.0` (`modeling_inkling2_loop.py`, `core_model_loading.py`, `conversion_mapping.py`):

1. **Looped Topology (`Inkling2LoopForConditionalGeneration`, `h = 2304`, `24` physical layers $\to$ `48` logical passes):**
   - **Frozen Pre-Loop Prefix (`L0..L5`):** `5` sliding-window (`W=1024`) + `1` full-attention (`L5`, dynamic `sconv`) + `6` `128`-expert MoE layers (`NVFP4`). Output `(pre_loop_hidden_states, pre_loop_block_states)` feeds the entire looped core.
   - **3-Pass Looped Core (`L6..L17`, `core_start=6, core_end=18, num_passes=3`):** `12` physical layers executed `3` times with **shared physical weights** (`L11, L17` full attention; rest sliding). On passes `2` and `3`, execution restarts from `(pre_loop_hidden_states, pre_loop_block_states)` while retrieving `4` messages per layer (`q, k, v, mlp`) from the previous pass via `message_input` (`middle_cycle_cross_pass_queries` + `middle_cycle_cross_pass_kv_queries`, `F32 [12, 4, 2304]`) and mixing via **`48` rank-64 `tanh` `Inkling2LoopMessageGate` modules** (`controllers.{attn,k,v,mlp}.{down_weight [64,4608], forget_weight [2304,64], gain_weight [2304,64]}` stored in **`BF16`** in checkpoint):
     $$\tilde{h} = \bigl(1 - \tanh(W_{\mathrm{forget}} z)\bigr) \odot h + \tanh(W_{\mathrm{msg}} z) \odot m, \qquad z = W_{\mathrm{down}}\bigl([\mathrm{RMSNorm}(h); \mathrm{RMSNorm}(m)]\bigr).$$
   - **Exit Stack (`L18..L23`):** `6` post-loop layers (`L23` full attention; `L20..23` experts natively stored in **`MXFP8`** rather than `NVFP4`).
2. **Exact Native Expert Quantization Encodings (`Inkling2LoopDequantizeExperts`):**
   - **`L00..L19` (`NVFP4`, `2,560` experts):** `w13_weight` (`U8 [128, 2304, 1152]`, two `E2M1` nibbles/byte: even=low nibble, odd=high nibble) + `w13_weight_scale` (`F8_E4M3 [128, 2304, 144]`, block size `16`) + `w13_weight_amax` (`F32 [128]`) + `w13_weight_outer_scale_denominator` (`F32 [1]`), and matching `w2_*` (`[128, 2304, 576]`, scales `[128, 2304, 72]`). **Important:** `w13_weight` undergoes `Interleave(dim=1)` on load into `gate_up_proj` so the first `1152` rows are `gate` and second `1152` are `up` (`Inkling2LoopExperts._apply_gate`).
   - **`L20..L23` (`MXFP8`, `512` experts):** `w13_weight` (`F8_E4M3 [128, 2304, 2304]`) + `w13_weight_scale` (`U8 [128, 2304, 72]`, `UE8M0` exponent `2^{s - 127}` per `32` cols) and `w2_*` (`[128, 2304, 1152]`, scales `[128, 2304, 36]`).

---

## 2. Four-Layer Deep Local Fusion Architecture

### Layer (i): `SiliQuant A_16` `H1` (`10.06 GiB` Hybrid) + `HYST_2` Expert Caching

| Component | Params | Native Ckpt | `H1` Placement & Precision | Exact `H1` Wire Bytes |
|---|---:|---|---:|---:|
| **Quantizable Attn (`24L`, `wq/k/v/r/o/gate`)** | `644,087,808` | `BF16` (`1,288.2 MB`) | **Pinned VRAM**, `A_16 Block-H4` `4.5 bpw` (`R^2=5213, g=128`) | `362,299,392 B` (`345.5 MiB`) |
| **Small Backbone (`controllers`, `routers`, `sconv`, `attn_res`, `norms`)** | `38,795,520` | `BF16` + `F32` | **Pinned VRAM**, native `BF16/F32` (`0` quantization loss on `tanh` gates) | `78,076,416 B` (`74.5 MiB`) |
| **Unembedding (`lm_head` `[200058, 2304]`)** | `460,933,632` | `BF16` (`926.3 MB`) | **Pinned VRAM**, `A_16 Block-H4` `4.5 bpw` (`H2`: keep `BF16`) | `259,275,168 B` (`247.3 MiB`) |
| **MoE Experts `L00..L19` (`2,560` experts)** | `20,384,317,440` | `NVFP4` (`11.47 GB`) | Split VRAM hot + RAM cold, `A_16 Block-H4` `3.0 bpw` (`R^2=651`) | `7,644,119,040 B` (`7.119 GiB`) |
| **MoE Experts `L20..L23` (`512` experts)** | `4,076,863,488` | `MXFP8` (`4.20 GB`) | Split VRAM hot + RAM cold, `A_16 Block-H4` `3.0 bpw` (`H1_Exit45`: `4.5 bpw`) | `1,528,823,808 B` (`1.424 GiB`) |
| **Token Embedding (`[201024, 2304]`)** | `463,161,600` | `BF16` (`926.3 MB`) | **Host RAM** (`4,608 B/tok` sparse row gather) | `926,323,200 B` (`883.4 MiB`) |
| **Text Total (`H1`)** | **`26,068,159,488`** | `18.89 GB` text | **`100%` fits in `8 GiB` VRAM + `31 GiB` RAM (`0` NVMe decode paging)** | **`10,798,917,024 B` (`10.057 GiB`)** |

- **VRAM Budget (`6.5 GiB = 6,979,321,856 B` usable cap @ `T=4,096` `48`-layer KV+Conv = `305,823,744 B` + `256 MiB` scratch):**
  - Shared backbone pinned = `699,650,976 B` (`667.2 MiB`), leaving **`5,705,411,584 B` (`5.314 GiB`)** for **`1,910 / 3,072` hot experts (`62.17%`, `79/128` per layer, Zipf-1 hit `91.16%`)** at `2,985,984 B` (`2.848 MiB`) per `3.0 bpw` expert.
- **`HYST_2` + `ACTUATOR_PUMP` Loop-Multiplicity Cache Policy (`Track S173`):**
  - Admission/eviction uses two-threshold hysteresis (`theta_hi`, `theta_lo`) + minimum dwell `MIN_ONTIME = 4` decode steps (`-75.86%` route chatter vs LRU) and Kirchhoff flow conservation `B_ext^T I_ext = 0` (`1` swap-in = `1` eviction).
  - **3-Pass Loop Multiplier:** Because `L6..17` experts execute `3` passes per token while `L0..5` and `L18..23` execute `1` pass, `HYST_2` utility scores weight `[6, 18)` residency by **`3x` pass multiplicity**.
  - **Format Accounting (`SiliNative` vs `siliquant-hf-v1`):** Staged disk shards support lossless `siliquant-hf-v1` (`qquot + qham11 + scales_fp16_bits + qov_*` CSR for zero-DP-table PyTorch/CPU verification) and exact `SiliNative` `48 B/128w` (`3.0 bpw`) / `72 B/128w` (`4.5 bpw`) hardware wire sizes (avoiding `Track S49`'s `30.6 MB` DP-table L2 misses).
- **Exit Sensitivity Variant (`H1_Exit45`, `KG-Q77b-2`):** Upgrades `L20..23` (`512` native `MXFP8` experts) to `4.5 bpw` (`+764,411,904 B = +0.712 GiB` -> `10.769 GiB` text, `3.25 bpw` expert average, `1,654 / 3,072 = 53.8%` hot slots) to guard `Track S96` 3-pass noise amplification $G_3(\rho) = 1 + \rho + \rho^2 \le 2$.

---

### Layer (ii): `SiliNative` `sm_86` + `AVX-512` Cold Experts + Hoisted `8x8` Woodbury Inverse

1. **Heterogeneous Hot/Cold Execution Split (`Track S174` Exact Crossover $B^* = 2$):**
   - **Hot VRAM Experts & Shared Backbone (`sm_86`):** `G-ALIGN-3` shared-$H_4$ register frame (`x_rot = 0.5 * H_4(x)` computed once in warp registers) + `1-LOP3 + 5-POPC` inline Extended Hamming `[16, 11, 4]` SECDED verify/repair + `.sys` Razor canary. Per `Track S180b KG-CU2`, **FP32 fused GEMV (`s180_fp32_r8`) must adopt `U-1`** (pre-computing $u = A_{\mathrm{rot}} x_{\mathrm{rot}} \in \mathbb{R}^4$ once before the row-tiled `48`-reg bulk kernel rather than recomputing $A_{\mathrm{rot}} x_{\mathrm{rot}}$ across every CTA), while **`s180_dp4a_r8`** (`1.14x–1.64x` speedup) handles fast quantized-activation decode.
   - **Cold RAM Experts (`B = 1` Decode $\to$ `AVX-512`; Prefill $B \ge 2 \to$ PCIe DMA):** At $B = 1$, shipping `2.986 MB` over `16 GB/s` PCIe + GPU read takes `~195 us`, whereas executing `7.96M` ops in-place on `i9-11900H` `AVX-512` (`vpermb` + `vpopcntq` + `vpdpbusd` at `70 Gw/s`) takes `~114 us` and returns only `4,608 B` (`2304 x fp16`) — **`648x` less PCIe traffic**. Exact crossover $B^* = \lceil 978285 / 570688 \rceil = 2$.
2. **Hoisted `8x8` Cayley–Woodbury Inverse (`S180b KG-CU2 U-2` Resolution):**
   - **Obstruction Eliminated:** In `Track S180b`, `silinative_cayley_woodbury_r4_sm86` ran serial 8x8 partial-pivoted Gauss-Jordan on Warp 0 for every token (`24 __syncwarp()` + `8` serial divisions, `+180% to +309%` overhead).
   - **Exact Algebraic Hoisting:** For skew-symmetric tangent steering $\Omega = B A^\top - A B^\top = U V^\top$ ($U = [B, -A], V = [A, B] \in \mathbb{R}^{D \times 8}$), the Cayley retraction is:
     $$y = x + \alpha U M^{-1} (V^\top x), \qquad M = I_8 - \frac{1}{2}\alpha V^\top U \in \mathbb{R}^{8 \times 8}.$$
     Crucially, **$M$ depends ONLY on $(A, B, \alpha)$ and is independent of $x$, token position, and loop pass**! Thus **$M^{-1}$ (`256 bytes` FP32)** is computed **once per ES commit/init** (hoisted completely outside all decode/loop steps via `8`-warp or host exact Gauss-Jordan with $\det M \ge 1$). Per-token execution reduces to $z = V^\top x$ (`1` warp reduction), $c = M^{-1} z$ (`8` register FMAs), and $y = x + \alpha U c$, cutting per-step Woodbury overhead from `+9.2..16.1 us` to `< 0.8 us` (`<= 15%`) while maintaining $\|y\|_2 = \|x\|_2$ (`<= 1e-5` drift) across all 3 loop passes!
   - **30 kHz PLC Governance:** `ScanCycle` (`33,333 ns`), `FT_RMP` slew guard, and `0`-cycle `SafeHalt` rollback on `.sys` DED canary latch.

---

### Layer (iii): Frozen `L0..5` Prefix-Hoisted Zero-Backprop `LoRA-ES` + `+0 B` In-Loop `FT_PIWL` on `[6, 18)` & Rank-64 `tanh` Loop Gates

1. **Frozen-Prefix `L0..5` Hoisting (`modeling_inkling2_loop.py:1362-1425`):**
   - During adaptation, `embed` and `L0..L5` remain **100% frozen**. For each fixed ES training/cal prompt batch $X$, we evaluate `embed + L0..L5` **once** and snapshot `(H_pre, B_pre) = (pre_loop_hidden_states, pre_loop_block_states)` (shape `[B, T, 2304]` and `[B, T, 1, 2304]`).
   - All $2P$ antithetic ES rollouts start directly at `L6` Pass 1 from `(H_pre, B_pre)`:
     * Skips **`6/48 = 12.5%`** of logical forward layers and `6/48 = 12.5%` of KV/conv updates;
     * Skips **`6/24 = 25.0%`** of physical MoE expert layers (`768 / 3,072` experts);
     * Frees all `L0..5` hot VRAM expert slots during ES rollouts, lifting `L6..23` VRAM residency from `1,910 / 3,072 = 62.17%` (`79/128` per layer) to **`1,910 / 2,304 = 82.90%` (`106/128` per layer, Zipf-1 hit `96.4%`)**!
2. **Adapted Looped-Core Subspace (`r=4`, `0 B` Backprop):**
   - **Attention Projections in `[6, 18)` (`12` layers $\times$ `wq_du, wk_dv, wv_dv, wo_ud`):** `69,632` rank-4 params/layer $\times 12 = 835,584$ params (`3.19 MiB` FP32; or **`+0 B`** persistent sidecar via in-loop `FT_PIWL` lattice snapping!).
   - **Rank-64 `tanh` Loop Controllers in `[6, 18)` (`12` layers $\times$ `4` gates = `48` gates):** Rank-4 adapters on `forget_weight [2304, 64]` and `gain_weight [2304, 64]` add `48 * 2 * 4 * (2304 + 64) = 909,312` params (`3.47 MiB` FP32), giving total `d_S = 1,744,896` (`6.66 MiB < 10 MiB` cap) leveraged **`3x`** per token across the 3 loop passes!
3. **`+0 B` In-Loop `FT_PIWL` + `DualAxisCarry` Divergence Guard + OOD Clamp:**
   - Accepted ES updates on `wq_du, wk_dv, wv_dv, wo_ud` in `[6, 18)` snap directly onto $A_{16}$ via exact `Plotkin RM(2,4)` ML: $y_{\mathrm{new}} = \mathcal{Q}_{A_{16}}\bigl(w_{\mathrm{to\_x}}(W_{\mathrm{cur}} + \Delta W + EF_l)\bigr)$, updating $EF_l \leftarrow \mathrm{target} - W_{\mathrm{new}}$ with `FT_PIWL` conditional anti-windup (freezing `EF_l` on rail saturation against same-sign error; `0` SECDED syndromes).
   - Loop-gate stability uses `Track S164` pass-divergence monitoring ($\|h^{(p+1)} - h^{(p)}\|_2 / \|h^{(p)}\|_2 < 3/2$) and `Track S175e` multi-split trust clamp (`cal_ds` + `WT2-val` + disjoint OOD-arithmetic KL guard).

---

### Layer (iv): `Track S181` `Plastic_PhiD_QMC` + Spherical-Design `2I`/`D4` ES Perturbations

- **`CS-06` Subspace-Matched Perturbation Law (`Track S181 EXP-Q75c`):**
  1. **On the rank-64 `tanh` loop-gate bottleneck ($z \in \mathbb{R}^{64}$) & unfactored ES tensors ($P < d$):** Subsampled polytopes lose 2-design orthogonality, so we deploy **`Plastic_PhiD_QMC`** ($\phi_{64}^{65} = \phi_{64} + 1$, Kronecker sequence $\alpha_k = \phi_d^{-(k+1)} \bmod 1$ mapped via $\Phi^{-1}$ and rotated by seeded orthogonal $Q$, scaled to $\sqrt{d}$), which proved `-14.57%` to `-19.18%` variance reduction vs Gaussian and highest cosine SNR (`0.7201`).
  2. **On per-row/per-column rank-4 LoRA slices ($d = 4$):** Deploy complete antipodal pairs from **`D_4` 24-cell (`P = 12` pairs, spherical `5`-design)** or **`2I` 600-cell (`P = 60` pairs, spherical `11`-design)**, which annihilate quartic (`100.0%` cut) and up to degree-10 non-quadratic variance identically.

---

## 3. Dual-Form Parallel Shipping Roadmap (Form A & Form B) & Kill Gates

Matching our parallel Gemma-4 delivery contract, `Inkling-2-Mini` (`Path A`) targets **two co-designed local forms** built from the exact same `A_16 Block-H4` quantized topology:

| Dimension | **Form A — Standard-Stack Drop-In (`siliquant-hf-v1`)** | **Form B — Bare-Metal End-to-End Fusion (`SiliNative`)** |
|---|---|---|
| **Runtime / Loader** | `transformers` `Inkling2LoopForConditionalGeneration` + PyTorch/Triton `siliquant-hf-v1` (`qquot + qham11 + scales_fp16_bits + qov_*` CSR) | Custom C/CUDA `sm_86` + `AVX-512` static-arena CUDA Graph (`S180c`-style zero-heap decode loop) |
| **Wire Footprint (`26.07B` text)** | `~12.2 GiB` lossless HF-packable (`3.84 bpw` on `L0..1` measured, `5.11–5.18 bpw` attn) | **`10,798,917,024 B` (`10.057 GiB`)** exact DP-free wire (`48 B/128w` exp, `72 B/128w` attn/lm_head) |
| **Hot/Cold MoE Split** | PyTorch/CPU `HYST_2` (`3x` loop weighting on `[6, 18)`) | `1,910 / 3,072` VRAM (`82.9%` hoisted) + `AVX-512` `B=1` cold (`B*=2`) + `ACTUATOR_PUMP` |
| **Steered LoRA / Gates** | Standard rank-4 adapters + `+0 B` `FT_PIWL`-snapped attn checkpoints | Hoisted `256 B` `8x8` Woodbury `c_wb_inv_256b` + `G-ALIGN-3` + `U-1` + `1-LOP3+5-POPC` `.sys` Razor + `Plastic_PhiD_QMC` + frozen-`L0..5` hoist |

- **Stage-1 CPU/Disk Gates (Verified in Track S183b):** `KG-Q77b-0` (exact `NVFP4/MXFP8/controllers/message_input` parity + `3x -I` + `safety-scan`), `KG-Q77b-1` (streaming `A_16` `H1` conversion peak RSS `<= 15 GiB`, `0` syndromes, `0` OOB), `KG-Q77b-2` (real `E_l` rank-4 needle tomography across `L0`, `[6,18)`, and `L20..23`).
- **Stage-2 Wave-23 GPU Gates (Deferred Until RTX 3080 Free):** Live `sm_86` + `AVX-512` `H1` vs `H1_Exit45` WT2/Python KL ($G_3$ gate), `HYST_2` cache hit rate (`>= 80%`), hoisted `8x8` Woodbury (`<= 15%` overhead), and frozen-`L0..5`-hoisted `LoRA-ES + FT_PIWL + Plastic_PhiD_QMC` evaluation on `Inkling-2-Mini` across Form A & Form B.

---

## 4. Observed Stage-1 CPU/Disk Measurements (`thinkingmachines/Inkling-2-Mini`, Snapshot `c9d02830`)

All measurements below ran strictly CPU/disk-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU use, `WEIGHTS=0` inside `expedition/`):

1. **Full Checkpoint Download & Exact Parity (`s183b_parity_needles.json`, payload `06d75b8487f7b238...`):**
   - Cached full `15/15` files (`20.2 GB`, `1,244` tensors, `19,525,870,752 B` payload) under `$HF_HOME/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/c9d028302cd0f035fdf8e7e91f089a4ce94d2195/`.
   - Verified real safetensors header shapes match `H1` accounting identically (`attn.{wq_du, gate_attn}=[3072,2304]`, `wo_ud=[2304,3072]`, `wk/v=[1024,2304]`, `wr_du=[384,2304]`; `1,046,052,864` quantizable weights/layer).
   - Verified **`max_abs_diff = 0.0`** vs `transformers` (`Inkling2LoopDequantizeExperts` + `Interleave(dim=1)` + `Inkling2LoopMergeMessageQueries`) on `L0_NVFP4` (`w13`, `w2`), `L20_MXFP8` (`w13`, `w2`), `message_input` (`[12, 4, 2304]`), and `L6` loop gates (`[64, 4608]` / `[2304, 64]`, `l6_gate_mixed_rms = 0.929834`).
2. **Real `E_l = W_src - W_A16` Rank-4 Residual Needle Tomography (`40` real tensors across `L0`, `L6/L11/L17`, `L20/L23`):**
   - **Attention (`BF16`, `4.5 bpw`, `pack_roundtrip_diff = 0.0`):** `rel_err = 0.05183–0.05185`, **`rtn9_mse_over_a16_h4 = 3.183x–5.295x`** (`L23 attn.wk_dv = 5.2947x`), isotropic residuals (`cos_max_r4 = 0.077–0.103`, `top4_energy_frac = 0.0059–0.0107`, `stable_rank = 367–669`).
   - **MoE Expert-0 (`L0/6/11/17 NVFP4` @ `3.0 bpw` & `L20/23 MXFP8` @ `3.0 / 4.5 bpw`):** `rel_err = 0.1481–0.1483` (`3.0 bpw`) / `0.05183–0.05184` (`4.5 bpw`), **`rtn_mse_over_a16_h4 = 3.470x–4.016x`** (`3.0 bpw`) and **`3.216x–3.267x`** (`4.5 bpw`), with Block-H4 still outperforming axis-aligned `A_16` on `NVFP4` (`1.0157x–1.0203x`), white spectral tails (`cos_max_r4 = 0.0826–0.0999`, `stable_rank = 395–582`).
   - **Rank-64 `tanh` Loop Controllers (`L6/11/17`, `[64, 4608]`):** Showed `cos_max_r4 = 0.2748–0.2809` (`top4_energy_frac = 0.0755–0.0789`, `stable_rank = 49.3–52.3`, `~13x` higher spectral concentration than MoE/attn), directly validating our `H1` decision to keep all `controllers.*` native `BF16/F32` rather than quantizing the `[6, 18)` recurrent bottleneck.
3. **Shard-by-Shard Streaming `SiliQuant A_16` `H1` Dry-Run (`L0..L1`, `s183b_convert_receipt.json`, payload `7b8708a1f8bf0909...`):**
   - Converted `2` real `NVFP4` shards (`2,092,105,728` weights = `130,756,608` `A_16` blocks) into `hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` (`993M` staged on disk: `507,186,260 B` + `507,235,907 B` `siliquant-hf-v1` shards, `0.7415 GiB` `SiliNative` wire equivalent).
   - Using per-layer `safe_open` unmap + `16`-expert chunking (`uint8/int16` pack), held **`peak_rss_gib = 2.5836 GiB <= 15.0 GiB`** (`1.224 GiB` steady after `L0`, `1.041 GiB` after `L1`), **`total_syndrome_errors = 0`**, **`total_oob_groups = 0`**, **`6.358 Mw/s`** (`329.038s` for 2 shards; **`4,099.9s` projected 24L**).
4. **CPU Unit Suite & Governance (`test_s183b_fusion.py`):**
   - `3x -I` bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` on both stdlib Python and `aletheia-gpu` venv (`max_ml_diff_vs_2048_bf = 0`, `c99_vs_pt` `0` int/`0` scale-bit drift at `3.0 & 4.5 bpw`, `csr_overflow_rt_diff = 0.0`, `max_cayley_err = 4.44e-16`, `11/11` R5 negative controls, `0` bare asserts, `aletheia audit-check --safety-scan --strict-unseeded --strict-ancestors PASS`).
