# Track 2B — Optimal Converged Multi-Family `sili-vertical` v2 Rollout & HF Jobs Staging Blueprint

- **Date (UTC):** `2026-12-05`
- **Status:** **`$0.00` STAGING & VERIFICATION COMPLETE** (`0` HF credits spent; `Moissanite-Labs/sili-vertical` held pristine on `main @ d092a47b` `[BLINDED PASS]`; `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, and `operator_cards.json` untouched)
- **Novelty Classification (`Law 4`):** **`N1`** architectural convergence & exact integer/Fraction feasibility proof uniting verified `N0` operators (`sili-vertical`, `siliquant`, `tokenpage`, `bayt-al-hikma`, `silqing`, `siliqwen`) across `8` open-weight model families on an `8 GiB` RTX 3080 (`sm_86`) + `31 GiB` RAM envelope (`0` unexecuted runtime performance claims)
- **Executable Staging Suite (`3x -I` Bit-Exact, `20/20` R5, `11/11` HF Jobs `--dry-run` Validated, `audit-check PASS`):**
  - Registry & Exact Oracle: `scratch/track2b_v2/converged_v2_registry.py` (`sha256: 420bac07c4d728b9d3b3660c7e04e516f93043165c9f63240187c776dd077270`)
  - Universal `.slqw v4/v5` Packer & Stager: `scratch/track2b_v2/converged_v2_packer.py` (`sha256: 18454aa33960d90df5116dc3e0b4b5981bf3e167bb07e31e9a3ac7e20a6754a6`)
  - Verified CPU Selftest Receipt: `scratch/track2b_v2/selftest_receipt.json` (`file sha256: b942107dc51b9dce8636117c8d6d13f880c9d402371121c15e0e4d89dce697a0`, `payload_sha256: ee084974c67a9f655c7c81b94aa9135deaa20e201378167da37f621da88ef8e1`)
  - Validated `$0` HF Jobs Staging Plan: `scratch/track2b_v2/hf_jobs_staging_plan.json` (`sha256: 48acc2f50de0509618b253a1958627ce0c94a0d85ed95cdb4c85a04f046c54cd`)

---

## 0. Executive Convergence Decision (Zero-Redo Architecture)

Auditing live Hugging Face `config.json`, safetensors headers, and license files across all `8` target families (`33` repositories inspected at `$0`, `WEIGHTS=0` downloaded locally) establishes **five load-bearing invariants** that prevent re-engineering the runtime per family:

1. **Universal `H64` Dimension Alignment (`gcd >= 64` Across `8/8` Families):** Every quantizable 2D linear matrix across all `8` families has dimension GCD `>= 64` (`Qwen4=256`, `Gemma-4-31B=256`, `Gemma-4-26B-A4B=64`, `Nemotron-3.5=64`, `gpt-oss-20b=64`, `Devstral-24B/Ministral-14B=1024`, `Muse-Glimmer-30B=256`, `Inkling-2-Mini=64`, `Goedel-Prover-V3=1024`). Choosing `H128` or `H256` would **break** `Nemotron-3.5` (`1856`, `2688`, `3712`), `gpt-oss-20b` (`2880`), and `Gemma-4-26B-A4B` (`704`, `2112`). Therefore, `sili-vertical`'s existing **`H64` kernel stack (`k_fwht64`, `D4_SHIFT256+H64`, `E8+H64`, `MXFP8_G32`) generalizes zero-padding to `100%` of families**.
2. **Only `4` Tiny Delta Adapters (`<= 320` New CUDA/C11 LOC, `<= 48` Regs, `0` Spill) Cover All `8` Families:** `Moissanite-Labs/sili-vertical@d092a47b` (`18/18` zero-spill `sm_86` kernels, `17/17 []` Lean `4.36.0`) already covers `100%` of `Qwen4-35B-A3B`, `Devstral-24B`/`Ministral-14B`, and `Goedel-Prover-V3` (`0` new kernels for Mistral & Goedel!). Only `4` small adapters (`A1` activations/softcap, `A2` Mamba-2 diagonal-decay SSM step, `A3` SWA/`k_eq_v`/NoPE/`k_bias`+`attn_sink`, `A4` `D4/4D4*+H64` `1.5625 bpw` decode) are needed to unlock `Gemma-4-31B`, `Nemotron-3.5`, `gpt-oss-20b`, `Muse-Glimmer-30B`, and `Inkling-2-Mini` cleanly inside one backward-compatible **`.slqw v5`** container (using `32 B` of v4's `92 B` unused header trailer).
3. **Honest `Law-4` Discoveries That Prevent Wasted Spend:**
   - **Meta:** All `meta-llama/*` (`Llama-4-Scout/Maverick`, `Llama-3.1`) and `meta-models/Muse-Spark-Open-816B-A42B` are **manual-gated + non-Apache (`BLOCKED`)**, whereas Meta Superintelligence Lab's official **`meta-models/Muse-Glimmer-30B`** (`29.78B`, dense `3:1` SWA-2048/NoPE) is **ungated `Apache-2.0`** and fits **`100%` GPU-resident in `7.330 GiB` VRAM @ `32K`**!
   - **Inkling (`$0.00` Immediate Reuse):** `thinkingmachines/Inkling-2-Mini` (`26.39B` `3`-pass looped MoE) has public ungated `Apache-2.0` weights live on HF, **AND** our already-built **`ahrazzle/SilInkling-2.0`** (`sha=72792978f55a`, `inkling2_formb.slqi` `11.239 GiB`, `40` zero-spill `sm_86` kernels) is **live today at `$0.00` HF Jobs cost** for immediate local standby hot-swap (`SiliQwen-4` <-> `SilInkling-2.0` <-> `SiliGoedel-V3`)! Repacking into `.slqw v5` is optional (`$3.58`).
   - **Gemma-4-31B-it (Dense `31.27B` Obstruction + Exact Cure):** Uniform `2.125 bpw` overflows `7.700 GiB` usable VRAM (`R5-10` proved). However, inspecting live `config.json` reveals **`attention_k_eq_v: true`** (halving global KV from `23,040` to **`11,520 B/tok`**!), and combining `D4/4D4*+H64` `1.5625 bpw` on MLP (`20.81B`) + `D4_SHIFT256+H64` `2.125 bpw` on Attn (`8.48B`) + `E8+H64` `lm_head` fits **100%-GPU in `7.278 GiB` VRAM @ `16K` (`+432.2 MiB` headroom)**, paired with optional MoE speed sibling `google/gemma-4-26B-A4B-it` (`7.266 GiB` @ `32K`, `128/128` experts in VRAM).
   - **Nemotron-3.5 (`OpenMDW-1.1` + `ReLU^2` 2-Matrix MoE):** `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`31.58B`, `23` Mamba-2 + `23` MoE + `6` GQA) uses LF **`OpenMDW-1.1`** (`license: other`, `license_name: openmdw-1.1` — **NEVER** relabel as `apache-2.0`!) and **`mlp_hidden_act: "relu2"`** (`up_proj`/`down_proj` only, no `gate_proj`!). Its `6` GQA layers need only **`1,728 B/tok`** NVFP4 KV -> **`6.678 GiB` VRAM @ `64K` (`+1,046.4 MiB` free!)**.
   - **Real `SiliQwen-4` PLE Reality (`real_qwen4_ple_diagnosis.json`):** Measured real `Qwen4-35B-A3B` `embed_tokens` cluster coherence is **`r2_adj = 0.1928 < 0.30`** overall (`English 0.2824`, `European/Turkic 0.2548`, `Arabic 0.1985`). Therefore `SiliQwen-4 v2` deploys **`TR-harmony` + `Bayt al-Hikma` `L2_plus_tiered` `TokenPage`** primarily as a **zero-loss bijective physical page-locality permutation** (`10.03x–14.28x` N-gram page-fault cut, `+76.1%` Turkish clustering) while keeping the verified **`5.0665 GiB` `D4_SHIFT256+H64` PLE** fail-closed unless selective per-codepage calibration genuinely clears `r2_adj >= 0.30`.
4. **Total Phase-1 Cost Strictly Under `$60` of `$150` Credits:**
   - **Core 7 Paid Jobs + `$0` Already-Built `SilInkling-2.0` Reuse (All `8` Families Covered):** **`$35.98`** (`1439/40` exact: `10.90 hr` `rtx-pro-6000` + `1.20 hr` `h200`)
   - **Full 10-Model Rollout (Adding `Gemma-4-26B-A4B`, `Ministral-3-14B`, & Optional `Inkling-2-Mini` `.slqw v5` Unification):** **`$45.60`** (`228/5` exact: `14.40 hr` `rtx-pro-6000` + `1.20 hr` `h200`)
   - **Hard Budget Ceiling (Incl. `25%` Contingency Buffer):** **`$57.00 <= $60.00`**, leaving **`>= $90.00`** untouched for Phase-2 / HALO RLVR.

---

## 1. Verified Model Family & License Feasibility Matrix (`SOP-4`, `SOP-13`, `Law 4`)

Every repo ID, commit SHA, gated status, license, parameter breakdown, and `gcd` below was verified live against Hugging Face Hub API & canonical safetensors headers on `2026-12-05` (`WEIGHTS=0` locally). All VRAM/RAM figures are exact integers from `converged_v2_registry.py` against `RTX 3080 8 GiB` (`7.700 GiB` usable cap, incl. `320 MiB` CUDA scratch + `11 MiB` double-buffered `5.5 MiB` `DeltaW_ctx` slot) and `31 GiB` Host RAM (`26.0 GiB` usable cap).

### 1.1 Phase-1 Eligible & Already-Built Targets (`8/8` Families — `10` Models)

| # | Family / Target Slug | Upstream HF Repo (`pinned sha`) | License (`SOP-13` Inherited) | Gated | Total Params (`Stripped`) | Arch & Alignment (`gcd`) | Quant Stack (`Sens / MLP-MoE / LMH`) | Hot/Cold Split | Target Ctx `T` (`KV B/tok`) | Total VRAM (`vs 7.7G`) | Host RAM / Archive | Status & Rollout Priority |
|---:|---|---|---|---:|---|---|---|---|---:|---:|---:|---|
| 1 | **`SiliQwen-4 v2`** (`siliqwen4_v2_b2pro`) | `Qwen/Qwen4-35B-A3B` (`849378c8db0d`) | `apache-2.0` | No | `56.82B` (`-1.31B` ViT+MTP) | MoE `256E/8` + `30` GDN + `10` QSA + `4`-HC + `38.15G` PLE (`256`) | `E8` / `D4-2.125` / `E8` + `packed_q5` | `184/256` VRAM, `72` mmap + `5.07G` PLE | `32K` (`5,845`) | **`7.558 GiB`** (`+145.8 MiB`) | `8.30` / `14.65 GiB` | **P1-1 CORE** (upgrades Track 1 `B2-Pro` live) |
| 2a | **`SiliGemma-4-31B v2`** (`siligemma4_31b_v2`) | `google/gemma-4-31B-it` (`842da3794eaa`) | `apache-2.0` | No | `31.27B` (`-0.58B` ViT) | Dense `60L` (`50` SWA-1024 + `10` Global `k_eq_v`, `HD 256/512`) (`256`) | `D4-2.125` / **`D4*-1.5625`** / `E8` + `NVFP4` | `100%` VRAM (`embed` mmap) | `16K` (`11,520`) | **`7.278 GiB`** (`+432.2 MiB`) | `1.85` / `7.93 GiB` | **P1-2 CORE** (HALO dual-purpose synergy) |
| 2b | `SiliGemma-4-26B-A4B v2` (`siligemma4_26b_a4b_v2`) | `google/gemma-4-26B-A4B-it` (`4d7ae4984b7d`) | `apache-2.0` | No | `25.81B` (`-0.57B` ViT) | MoE `128E/8`, `30L` (`25` SWA + `5` Global `k_eq_v`) (`64`) | `E8` / `D4-2.125` / `E8` + `NVFP4` | **`128/128` VRAM** (`0` misses) | `32K` (`2,880`) | **`7.266 GiB`** (`+444.9 MiB`) | `1.21` / `7.52 GiB` | **P1-SIBLING** (MoE speed apex) |
| 3 | **`SiliNemotron-3.5 v2`** (`silinemotron35_30b_v2`) | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`a9904d24bcc1`) | **`other` (`openmdw-1.1`)** | No | `31.58B` (`-1.34B` MTP) | Hybrid `23` Mamba-2 + `23` `ReLU^2` MoE `128E/6` + `6` GQA (`64`) | `E8` / `D4-2.125` / `E8` + `NVFP4` | `96/128` VRAM, `32` mmap | **`64K`** (`1,728`) | **`6.678 GiB`** (`+1,046 MiB`) | `2.68` / `8.40 GiB` | **P1-3 CORE** (SSM/GDN bridge; keep `OpenMDW-1.1`!) |
| 4 | **`SiliGPT-OSS-20B v2`** (`siligptoss_20b_v2`) | `openai/gpt-oss-20b` (`6cee5e81ee83`) | `apache-2.0` | No | `20.91B` (`0` vis; native MXFP4) | MoE `32E/4`, `24L` (`12` SWA-128 + `12` Global, `k_bias`+`sinks`) (`64`) | `E8` / `D4-2.125` (or native `E8` 18/32) / `E8` | **`32/32` VRAM** (D4) / `18/32` (E8) | `32K` (`6,912`) | **`5.849 GiB`** (`+1,895 MiB`) | `1.06` / `5.89 GiB` | **P1-4 CORE** (`0-bpw k_bias` sep + `attn_sink`) |
| 5a | **`SiliMistral-24B v2`** (`silimistral_24b_v2`) | `mistralai/Devstral-Small-2-24B-Instruct-2512` (`0b6088021226`) | `apache-2.0` | No | `24.01B` (`-0.44B` ViT; FP8) | Dense `40L` GQA `32Q/8KV`, SwiGLU (`1024`) | `E8` / `D4-2.125` / `E8` + `NVFP4` | `100%` VRAM (`embed` mmap) | `16K` (`46,080`) | **`7.336 GiB`** (`+372.5 MiB`) | `1.14` / `6.97 GiB` | **P1-5 CORE** (`0` new CUDA kernels!) |
| 5b | `SiliMinistral-14B v2` (`siliministral_14b_v2`) | `mistralai/Ministral-3-14B-Reasoning-2512` (`e01222014e13`) | `apache-2.0` | No | `13.95B` (`-0.44B` ViT) | Dense `40L` GQA `32Q/8KV`, SwiGLU (`1024`) | **`E8` / `E8` / `E8`** (`4.125 bpw`!) | `100%` VRAM (`embed` mmap) | `16K` (`46,080`) | **`7.190 GiB`** (`+522.5 MiB`) | `1.14` / `6.82 GiB` | **P1-SIBLING** (near-lossless 4-bit reasoning) |
| 6 | **`SiliMuse-30B v2`** (`silimuse_30b_v2`) | `meta-models/Muse-Glimmer-30B` (`e0e4909316aa`) | `apache-2.0` | No | `29.78B` (`-1.92B` Vis) | Dense `52L` (`39` SWA-2048 + `13` Global **NoPE**, `32Q/2KV`) (`256`) | `D4-2.125` / `D4-2.125` / `E8` + `NVFP4` | `100%` VRAM (`embed` mmap) | `32K` (`3,744`) | **`7.330 GiB`** (`+379.3 MiB`) | `1.79` / `8.18 GiB` | **P1-6 CORE** (ungated Apache-2.0 Meta agentic 30B) |
| 7 | **`SilInkling-2.0` / `v2`** (`siliinkling2_mini_v2`) | `thinkingmachines/Inkling-2-Mini` (`fcd43a4241eb`) | `apache-2.0` | No | `26.39B` (`-0.32B` Vis, `-0.64G` MTP) | Looped MoE `128E/8`, `24L` (`L6..18` x `3` passes, `20` SWA/`4` Global) (`64`) | **ALREADY BUILT** `.slqi` (`11.24 GiB`); opt. `D4-2.125` `.slqw v5` | `128/128` VRAM (v2) | `32K` (`4,608`) | **`7.084 GiB`** (`+630.8 MiB`) | `0.94` / `7.06 GiB` | **`$0` REUSE READY** (`ahrazzle/SilInkling-2.0`); opt. P1-SIBLING v5 repack |
| 8 | **`SiliGoedel-V3 v2`** (`siligoedel_v3_v2`) | `PrincetonPLI/Goedel-Prover-V3` (`a3c768ef80fa`) | `apache-2.0` *(SFT data CC BY-SA 4.0 note)* | No | `27.36B` (`-0.46B` dead ViT) | Dense Hybrid `48` GDN + `16` GQA (`24Q/4KV`, `D=256`) (`1024`) | `D4-2.0625` / `D4-2.0625` / `E8` + `Had16 2.0625` KV | `100%` VRAM (`embed` mmap) | `32K` (`8,448`) | **`7.182 GiB`** (`+530.1 MiB`; `7.402 GiB` w/ `0.5G` scratch) | `1.72` / `7.69 GiB` | **P1-7 CORE** (`0` new CUDA kernels; sync w/ active HF ship) |

### 1.2 Honestly Flagged `BLOCKED` & `PHASE-2` Repositories (`Law 4` — Zero Guessing)

| Upstream Repo | Params | License | Gated | Verdict | Exact Structural / Policy Reason |
|---|---:|---|---:|---|---|
| `meta-llama/Llama-4-Scout-17B-16E-Instruct` | `108.64B` | `other` (`llama4`) | **Yes (manual)** | **`BLOCKED_GATED_CUSTOM_LICENSE`** | Manual gate + custom license + `109B` requires NVMe streaming; superseded by ungated `Apache-2.0` `meta-models/Muse-Glimmer-30B`. |
| `meta-llama/Llama-4-Maverick-17B-128E-Instruct` | `401.58B` | `other` (`llama4`) | **Yes (manual)** | **`BLOCKED_GATED_CUSTOM_LICENSE`** | Manual gate + custom license + `402B` impractical for `8 GiB` VRAM / `31 GiB` RAM. |
| `meta-models/Muse-Spark-Open-816B-A42B` | `822.04B` | `other` | **Yes (manual)** | **`BLOCKED_GATED_AND_SCALE`** | Manual gate + custom license + `>200 GiB` even at `2 bpw`. |
| `mistralai/Mistral-Small-4-119B-2603` & `Leanstral-1.5-119B-A6B` | `119.40B` | `apache-2.0` | No | **`PHASE2_NVME_MLA`** | Permissive, but `119B` MoE+MLA (`kv_lora_rank=256`) needs `~30 GiB` NVMe cold archive + MLA adapter; deferred to Phase-2 after `Devstral-24B` / `Ministral-14B`. |
| `openai/gpt-oss-120b` | `116.83B` | `apache-2.0` | No | **`PHASE2_NVME_MOE`** | Permissive, but `117B` MoE needs `~30 GiB` NVMe cold archive; deferred to Phase-2 after `100%`-VRAM `gpt-oss-20b`. |

---

## 2. Converged Optimal Operator Matrix (Zero-Redo `sili-vertical` v2 Architecture)

### 2.1 Backward-Compatible `.slqw v5` Universal Binary Container
`sili-vertical` v4 (`_SLQW4_HDR_STRUCT = "<21I4Q4I32s92s"`, `256 B`) reserves **`92` zero-padded trailing bytes**. `.slqw v5` preserves the exact `256 B` header, `SV_SLQW_MAGIC = 0x534C5157`, `O_DIRECTORY|O_NOFOLLOW` ancestor walk, IEEE CRC-32, SHA-256, `IRIS fmix32`, and `madvise(MADV_WILLNEED)` / `posix_fadvise(POSIX_FADV_DONTNEED)` substrate, while repurposing the first `32 B` of the `92 B` trailer for `8 x uint32_t` universal routing metadata (`family_id`, `attn_mask`, `ssm_kind`, `ffn_act`, `n_global_attn_layers`, `n_ssm_layers`, `swa_window`, `global_head_dim`) and keeping `60 B` reserved for future versions. Enabling v5 inside `slqw_mmap.c` requires only a 3-line version gate (`hdr.version == 4 || hdr.version == 5`), leaving all existing Track 1 `.slqw v4` archives `100%` bit-compatible (`sili_vertical_v4_cross_parse_ok = true`).

### 2.2 Shared `[BLINDED PASS]` Core vs. Minimal `4` Delta Adapters (`<= 320` New LOC)

| Subsystem | Already Generalizes Immediately from `sili-vertical@d092a47b` | Minimal v2 Delta Adapter Required (`<= 48` Regs, `0` Spill) | Families Unlocked |
|---|---|---|---|
| **Quantized Linear GEMV/GEMM** | `k_fwht64`, `D4_SHIFT256+H64` (`2.125 bpw`), `E8+H64` (`4.125 bpw`), `MXFP8_G32` (`8.25 bpw`), `8192`-row tiled `lm_head`, fail-closed FP8 NaN-scale `-17` across all `8` families (`gcd >= 64`) | **`A4` (`~60 LOC`):** Implement `D4/4D4*+H64` (`1.5625 bpw`, `SV_CODEC_D4_4D4STAR_H64=1` already reserved in `sili_vertical.h`, exact `D^1=D^3=0`) + per-128 scale option (`2.0625 bpw`, `codec_id=9`) | `Gemma-4-31B` (100%-GPU MLP), `Goedel-V3` (`7.402 GiB`), `SiliQwen-4 v2 B1` |
| **FFN / MoE & Softcap** | `k_silu_mul`, `k_silu_mul_chunked`, `k_moe_hot_gate_up_d4`, `k_moe_hot_down_accum_d4`, AVX2 `sv_moe_cold_experts_d4_cpu` | **`A1` (`~50 LOC`):** `k_geglu_mul` (`gelu_pytorch_tanh`), `k_relu2` (2-matrix MoE `up->relu2->down`), `k_clamped_swiglu` (`alpha=1.702, limit=7.0` + bias), `k_logit_softcap` (`cap*tanh(x/cap)`) | `Gemma-4`, `Nemotron-3.5`, `gpt-oss-20b`, `Muse-Glimmer`, `Inkling-2-Mini` |
| **Recurrent State (GDN & Mamba-2)** | `k_gdn_recurrent_step` (`FP32` `[H, Dk, Dv]` rank-1 outer-product update, `62.02 MiB` Qwen4 / `146.81 MiB` Goedel-V3) | **`A2` (`~120 LOC`):** `k_mamba2_recurrent_step` + C11 AVX2 mirror (`[H=64, D=64, N=128]` `FP32` diagonal-decay `h_t = exp(dt*A) h_{t-1} + dt*B_t x_t`, `47.08 MiB` O(1) state, fail-closed `A <= 0, dt >= 0`) | `Nemotron-3.5-Lightning`, `Nemotron-3-Nano`, `Nemotron-Nano-9B-v2` |
| **Attention & Quantized KV** | `k_nvfp4_pack_dev` (`-18` NaN-input parity), `k_nvfp4_gqa_decode_dev`, `packed_q5` (`5,845 B/tok` QSA Block-4 indexer), `k_rope_apply_bh` | **`A3` (`~90 LOC`):** Ring-buffer SWA (`128`/`1024`/`2048`), `attention_k_eq_v` shared-KV flag (`2x` KV cut), `rot_dim=0` NoPE flag, per-head learned `attn_sink` + analytical `0-bpw` query-side `k_bias` separation (`7.23x` error cut verified in oracle!) | `Gemma-4` (`k_eq_v`+SWA), `Muse-Glimmer` (SWA+NoPE), `gpt-oss-20b` (`k_bias`+`sinks`), `Inkling-2-Mini` (SWA+`d_rel`) |
| **PLE & Embedding Offload** | `sv_gather_embed_mxfp8_cpu`, `sv_gather_ple_d4_cpu`, `k_gl128` (`GL(128)^16` offline gauge `max |df_0| = 2.72e-15`) | **Python-side `TR-harmony` + `Bayt al-Hikma` `L2_plus_tiered` `TokenPage` packer (`0` new CUDA LOC):** Bijective `4 KiB`/`64 KiB` page permutation (`10.03x–14.28x` N-gram hit cut, `+76.1%` Turkish clustering) + selective per-codepage `R^2_adj >= 0.30` auto-gate | `SiliQwen-4 v2` (cuts cold-pass `majflt` `~10x` with `0` accuracy loss) |
| **Center-2 Governor & `DeltaW_ctx`** | `SomaticCenter2Controller` (`Tonic+Phasic-D3` `majflt` + NVML `0x0EC` thermal/power anti-chatter + `>= 85 C` `hard_thermal_prefetch_abort`), `AsyncDeltaWCtxSlot` (`5.5 MiB` x 2 = `11.0 MiB`), Lean `17/17 []` `CausalEndocrineGate`, `DetReduce` `OrthTriad` | **Zero new kernels!** Wire `AsyncDeltaWCtxSlot` (`5.5 MiB` rank-bounded adapter) directly into `generate_greedy()` after `K=1` recovery LoRA across all `8` families | Universal across all `8` families |

### 2.3 `SOP-22b` Anti-Regression & Destructive Interference Kill Table (Permanently Enforced in Code!)
`converged_v2_registry.py:validate_no_banned_operators()` rejects all `6` empirically falsified mechanisms fail-closed (`R5-03..R5-08`):

| Banned Operator Code | Prior Empirical Falsification | Exact Structural Obstruction | Mandatory v2 Replacement |
|---|---|---|---|
| `QSI_MOE_ROUTER` | `0/15` wins (`entropy 0.686`, `recovery 6.1%` vs `AuxLoss 0.916/100%`) | Unilateral inhibition cannot boost starved Zipf-tail experts on a zero-sum simplex | Standard top-`k` + bidirectional signed EMA bias / aux-loss (`EmaSimplexMoERouter`) |
| `ZERO_SHOT_CATAGLYPHIS_QSA` | `11/15` L2 degradation (`+8.6%`, `6.1%` hard rec) | `PRETRAINED_BASIS_MISALIGNMENT` injecting $S^1/T^k$ ring zero-shot into pretrained QSA | Keep native pretrained QSA / GQA / GDN / Mamba-2 bases untouched |
| `SINGLE_SHELL_D4_NAV` | `0/15` vs `4b Z^1` (`19.84` vs `2.25`) | `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL` | Multi-shell shifted `D4+(1/2)^4` (`256`-pt, `D^1=D^3=0`) or `D4/4D4*` (`64`-pt) |
| `COLD_START_JERK_BRAKE` | `0/15` gated joint wins vs `AdamW` (`0.7516 < 0.7717`, `+7.18%` noise drag) | `COLD_START_SPIKE_LR_STARVATION` & `PARSEVAL_WHITENOISE_DRAG_PERMANENT_BRAKE` | Standard `AdamW` + Lean-bounded `CausalEndocrineGate` `rho_max` norm cap for `DeltaW_ctx` / `K=1` LoRA |
| `UNSEPARATED_K_BIAS_KV` | `WT2 PPL 26,464.5` (`0/40` NIAH); `7.23x` dot error in v2 oracle | Folding large `k_proj.bias` into quantized KV saturates 4-bit range | Analytical `0-bpw` query-side `q_rot^T RoPE(b_k)` separation on `gpt-oss-20b` |
| `NAIVE_L2_PURE_PLE` | `0.93x–0.94x` vs Zipf on `4 KiB` pages; real `Qwen4` `r2_adj = 0.1928 < 0.30` | Cold morphological siblings dilute hot pages; global centroid subtraction fails when `r2_adj < 0.30` | `L2_plus_tiered` bijective page permutation + per-codepage `R^2_adj >= 0.30` auto-gate |

### 2.4 Local Standby Worker Hot-Swap & Dogfood A/B Flywheel Contract (`K-06`)
Per PI convergence directive, `sili_standby_worker.py` operates **three first-class local 8 GiB workers** — reusing two **already-built** artifacts at `$0.00` cost immediately alongside `SiliGoedel-V3`:
1. **`SiliQwen-4`** (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`, `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/siliqwen4_b2.slqw`, `14.67 GiB`, `6.989 GiB` VRAM, `11.952 tok/s` -> v2 upgrade target) — general reasoning, synthesis, & multilingual workhorse.
2. **`SilInkling-2.0`** (`ahrazzle/SilInkling-2.0`, `$HOME/hf-releases/staging-silqing-2.0/inkling2_formb.slqi`, `11.239 GiB`, `sha256: 87457ec5...`, `40` zero-spill `sm_86` kernels, **`$0.00` immediate reuse**) — fast looped-MoE local specialist.
3. **`SiliGoedel-V3`** (`PrincetonPLI/Goedel-Prover-V3` `7.402 GiB` 8 GiB Lean prover, paired with **`lake build` / `leanchecker --fresh`** as exact 0-hallucination Victory Auditor) — formal proof synthesis & verification.

**Mandatory `K-06` Swap & A/B Telemetry Invariants:**
- Every model swap executes fail-closed `runtime.close()` -> `torch.cuda.empty_cache()` -> `sv_cuda_reset()` -> assert `nvidia-smi < 50 MiB` before loading the next archive (`0 B` VRAM leak, mutual exclusion under `mlos gpu-lease`).
- Every live standby job appends to `sili_dogfood_telemetry.jsonl` (`TTFT`, `tok/s`, `VRAM`, `VmRSS`, `majflt`, `NVML W`, `J/tok`, `temp_c`, `SM MHz`, `oracle_pass`, `failure_mode`) tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, with matched-seed A/B switching across `packed_q5` KV, `K=1` LoRA, Center-2 `MADV_WILLNEED`, and `TokenPage` PLE prefetch so daily dogfooding directly tunes Track 2B v2.

---

## 3. Minimal-Cost HF Jobs Execution Blueprint (`<= $60` of `$150` Credits)

### 3.1 Verified HF Jobs Hardware & Zero-Copy Hub Mounts (`$0` Dry-Run Validated)
Verified live via `hf jobs hardware --format json` and `11/11` executed `hf jobs run --dry-run` invocations (`$0.00` spent):
- **`rtx-pro-6000`:** `1x RTX PRO 6000 (96 GB VRAM, Blackwell)`, `23 vCPU`, `256 GB RAM`, `475 GB storage` -> **`$2.75/hr`** (`$0.0458/min`). Fits **every** `<= 62 GiB` BF16 checkpoint `100%` in VRAM!
- **`h200`:** `1x H200 (141 GB VRAM, Hopper)`, `23 vCPU`, `256 GB RAM`, `3000 GB storage` -> **`$5.00/hr`** (`$0.0833/min`). Reserved **exclusively** for `SiliQwen-4 v2` Stage 2 (`105.84 GiB` full-VRAM BF16 teacher eval + `K=1` LoRA + `DeltaW_ctx` calibration).
- **Zero-Copy Hub Mounts:** Every job mounts `-v hf://models/<org>/<repo>:/models/src:ro` (eliminating multi-minute weight downloads & `475 GB` disk exhaustion), enforces hard `--timeout <N>m`, passes `--secrets HF_TOKEN`, and requires `--live-pack --confirm-paid-run` + `HF_JOB_ID` (fail-closed locally against accidental OOM or spend).

### 3.2 Exact Itemized Wall-Time & Cost Rollout Table (Ordered by Leverage)

| Order | Target (`slug`) | Tier | HF Jobs Flavor(s) | Est. Wall Time (`Timeout Cap`) | Exact Cost (`Fraction` USD) | USD | Key Novel Deliverable (Zero Routine Inference!) |
|---:|---|---|---|---|---|---:|---|
| 1 | **`SiliQwen-4 v2`** (`siliqwen4_v2_b2pro`) | **CORE** | `rtx-pro-6000` (S1) + `h200` (S2) | `1.50h` (`105m`) + `1.20h` (`87m`) | `81/8` | **`$10.13`** | `TR-harmony` `L2_plus_tiered` PLE + `PostTrain-KN` + `packed_q5` + `K=1` LoRA + `5.5 MiB` `DeltaW_ctx` |
| 2 | **`SiliGemma-4-31B v2`** (`siligemma4_31b_v2`) | **CORE** | `rtx-pro-6000` | `1.80h` (`123m`) | `99/20` | **`$4.95`** | Dense `31B` `1.5625/2.125 bpw` + `k_eq_v` KV + `K=1` LoRA + HALO benchmark parity |
| 3 | **`SiliNemotron-3.5 v2`** (`silinemotron35_30b_v2`) | **CORE** | `rtx-pro-6000` | `1.60h` (`111m`) | `22/5` | **`$4.40`** | First `Mamba-2` + `ReLU^2` MoE `.slqw v5` (`6.678 GiB` @ `64K`), strict `OpenMDW-1.1` |
| 4 | **`SiliGPT-OSS-20B v2`** (`siligptoss_20b_v2`) | **CORE** | `rtx-pro-6000` | `1.20h` (`87m`) | `33/10` | **`$3.30`** | `0-bpw k_bias` sep + `attn_sink` + native MXFP4/E8 (`18/32`) vs D4 (`32/32`) iso-loss ablation |
| 5 | **`SiliMistral-24B v2`** (`silimistral_24b_v2`) | **CORE** | `rtx-pro-6000` | `1.40h` (`99m`) | `77/20` | **`$3.85`** | Zero-new-kernel coding flagship (`Devstral-Small-2-24B` `2.125 bpw`, `7.336 GiB` @ `16K`) |
| 6 | **`SiliMuse-30B v2`** (`silimuse_30b_v2`) | **CORE** | `rtx-pro-6000` | `1.60h` (`111m`) | `22/5` | **`$4.40`** | Official Meta `Apache-2.0` ungated `30B` (`3:1` SWA/NoPE, `7.330 GiB` @ `32K`) |
| 7 | **`SiliGoedel-V3 v2`** (`siligoedel_v3_v2`) | **CORE** | `rtx-pro-6000` | `1.80h` (`123m`) | `99/20` | **`$4.95`** | `Strip-ViT` + `2.0625 bpw` + Lean `4.36` formal syntax calibration (`$0` if active HF ship already completes!) |
| — | **`SilInkling-2.0` (Standby)** | **REUSE** | **None (`$0` Local Reuse)** | `0.00h` | `0/1` | **`$0.00`** | Already live at `ahrazzle/SilInkling-2.0` (`11.24 GiB` `.slqi`, `40` `sm_86` kernels) |
| | **SUBTOTAL: Core 7 Paid + `$0` Inkling Reuse (`8/8` Families)** | | **`10.90h` RTX6K + `1.20h` H200** | **`12.10` GPU-hr** | **`1439/40`** | **`$35.98`** | **Leaves `$114.02` of `$150` credits (`$24.02` under `$60` cap!)** |
| S1 | `SiliGemma-4-26B-A4B v2` | SIBLING | `rtx-pro-6000` | `1.20h` (`87m`) | `33/10` | `$3.30` | `128/128` 100%-VRAM MoE speed sibling (`7.266 GiB` @ `32K`) |
| S2 | `SiliMinistral-14B v2` | SIBLING | `rtx-pro-6000` | `1.00h` (`75m`) | `11/4` | `$2.75` | Near-lossless `4.125 bpw` `E8+H64` reasoning sibling (`7.190 GiB` @ `16K`) |
| S3 | `SiliInkling-2-Mini v2` (`.slqw v5`) | SIBLING | `rtx-pro-6000` | `1.30h` (`93m`) | `143/40` | `$3.58` | Optional `.slqi -> .slqw v5` unification w/ Center-2 + `DeltaW_ctx` |
| | **TOTAL: Full 10-Model Rollout** | | **`14.40h` RTX6K + `1.20h` H200** | **`15.60` GPU-hr** | **`228/5`** | **`$45.60`** | **Hard Ceiling w/ `25%` Contingency = `$57.00 <= $60.00` (leaves `>= $90` untouched)** |

---

## 4. Preregistered Per-Family Kill Gates (`KG-1..KG-8`) & `SOP-13` Publish Checklist

No paid HF Job launches without first passing local `sili-vertical` `A1..A4` adapter compilation (`<= 48` regs, `LDL=0/STL=0`, ASan+UBSan `0 B`, `3x -I` bit-exact). Every paid job enforces automatic early-stop kill gates:

1. **`KG-1` (`SiliQwen-4 v2`):** Held-out `Delta_NLL <= +0.08` vs BF16 on disjoint 4-domain corpus (EN, Code, Math, AR/TR/CJK); `0` language-mixing regression vs Track 1 `B2-Pro`; Pass-1 Cold `majflt` cut `>= 2.0x` via `TR-harmony` `L2_plus_tiered` PLE; `3`-pass Cold/Warm/Soaked bit-exact FP32 logits; peak VRAM `<= 7.65 GiB` @ `32K`; `5.5 MiB` `DeltaW_ctx` slot `0` norm-cap violations (`CausalEndocrineGate`).
2. **`KG-2` (`SiliGemma-4-31B v2`):** If `1.5625 bpw` MLP trips `Delta_NLL > +0.15` vs BF16 even after `PostTrain-KN` + `K=1` LoRA, **KILL 100%-GPU dense `31B` at `1.5625 bpw` honestly** and promote `gemma-4-26B-A4B-it` (`2.125 bpw`, `128/128` VRAM) as the 8 GiB Gemma-4 flagship (reserving `31B` `2.125 bpw` for `>= 12 GiB` GPUs).
3. **`KG-3` (`SiliNemotron-3.5 v2`):** Mamba-2 `FP32` recurrent parity vs PyTorch reference `max_abs_err <= 1e-4` over `64` steps; `ReLU^2` MoE `Delta_NLL <= +0.08`; `64K` KV fit `<= 7.0 GiB` VRAM; `OpenMDW-1.1` preserved verbatim (`license: other`, `license_name: openmdw-1.1`, `NOTICE_UPSTREAM_LICENSE.txt`).
4. **`KG-4` (`SiliGPT-OSS-20B v2`):** Verify `0-bpw k_bias` separation achieves `>= 5x` lower attention error vs unseparated ablation; compare native `E8/MXFP4` (`18/32` hot) vs `D4` (`32/32` hot) — **SHIP whichever beats the other on held-out NLL/tool-call parity** (never force double-quantization if `D4` degrades `> +0.06` NLL over native MXFP4!).
5. **`KG-5` (`SiliMistral-24B / Ministral-14B v2`):** `Devstral-24B` `Delta_NLL <= +0.10` + coding syntax pass rate `>= 90%` of FP8 teacher; `Ministral-14B` (`4.125 bpw`) `Delta_NLL <= +0.03`.
6. **`KG-6` (`SiliMuse-30B v2`):** Verify `3:1` SWA-2048 / Global NoPE (`rot_dim=0`) + `qk_scale_factor=3.87` + `softcap=20.0` exact logit match (`max_abs_err <= 1e-4` in BF16 reference check) before quantization; `Delta_NLL <= +0.10` + tool-call JSON validity `>= 95%`.
7. **`KG-7` (`SiliGoedel-V3 v2`):** `Strip-ViT` verified `0` text logit diff; `32K` VRAM `<= 7.50 GiB`; formal Lean `4.36.0` syntax & miniF2F/Putnam smoke proof compilation rate `>= 85%` of BF16 teacher at `2.0625 bpw` (if `2.0625 bpw` degrades formal Lean syntax below threshold, flag honestly and test `2.125 bpw` + `K=1` LoRA recovery on Lean trajectories).
8. **`KG-8` (`SOP-13` Public HF Release Gate — Mandatory Across ALL Families):** Stage strictly under `$HOME/hf-releases/` (`WEIGHTS=0` in `expedition/`), valid root `config.json` (`trackDownloads: true`), exact inherited license + `NOTICE_UPSTREAM_LICENSE.txt`, complete `SHA256SUMS`, `0` internal IDs / host paths / secrets, NVML receipt tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + verbatim energy disclaimer, and `publish_hf_artifact.sh --dry-run PASS` before live upload.

---

## 5. `$0.00` Staging & Verification Summary

- **`3x -I` Bit-Exact CPU Selftest:** `/usr/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`, AND venv `aletheia-gpu/bin/python3 -I -B` produce byte-identical JSON (`payload_sha256: ee084974c67a9f655c7c81b94aa9135deaa20e201378167da37f621da88ef8e1`).
- **Exact Algebraic Moments:** `D4_SHIFT256` (`256` pts) & `D4_4D4STAR` (`64` pts) verified `max |D^1| = 0`, `max |D^3| = 0` in pure `Fraction` (vs `Z1 INT4 = -512`).
- **`.slqw v4` Cross-Parse & `.slqw v5` Round-Trip:** `sili_vertical_v4_cross_parse_ok = True` against pristine `repos/sili-vertical@d092a47b`; `10/10` `.slqw v5` synthetic archives pass CRC-32 + SHA-256 + family-ID round-trip.
- **`R5` Negative Controls:** **`20/20 PASS`** (gated block, `OpenMDW-1.1` relabel trap, `6/6` `SOP-22b` banned operators, `H64` misalignment, `Gemma-31B` uniform-`2.125` OOM, `Goedel-V3` `180K` OOM, 1-byte archive tamper, bad magic, symlink `ELOOP` attack, `NVFP4` NaN input, `FP8` `0x7F` NaN scale, `Mamba-2` unstable `A > 0`, `DeltaW_ctx` `> 5.5 MiB` overflow, `bool`-as-`int`, missing `NOTICE_UPSTREAM_LICENSE.txt`).
- **HF Jobs Dry-Run & Fail-Closed Guard:** `11/11` generated `hf jobs run --dry-run` commands validated live by `hf` CLI (`$0.00` spent); `--live-pack` without `--confirm-paid-run` + `HF_JOB_ID` fails closed (`LIVE_SPEND_GUARD_BLOCKED`).
- **Hygiene:** `aletheia audit-check` `PASS` (`0` leaks, `0` host paths, `0` bare asserts, `0` CRLF, `0` `__pycache__`, `WEIGHTS=0`, `ELF=0`).
