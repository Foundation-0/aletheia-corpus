# OPT3 Pre-Flight Audit: Muse Glimmer 1.5 (#2) and Inkling 2 Mini (#3)

Zero-download audit. Only small JSON metadata was fetched: HF API model records, `config.json`, `model.safetensors.index.json`, one 148 KB safetensors header via HTTP Range, and the 12 BF16 shard header JSONs already committed in `Moissanite-Labs/glimmer` (`verification/safetensors_headers/bf16/`). No weights were downloaded, no GPU work was run. All dimension claims below were computed from those verified headers, not guessed.

## 1. Upstream HF repo IDs, licenses, parameter counts (verified live via HF API)

| Model | Upstream repo | Revision | License | Params |
|---|---|---|---|---|
| #2 Glimmer 1.5 | `meta-models/Muse-Glimmer-1.5-30B` | `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa` | Apache-2.0 | 29,776,626,688 BF16 (27,854,780,928 text + 1,921,845,760 vision/projector); 12 shards, 59.55 GB |
| #3 Inkling 2 Mini | `thinkingmachines/Inkling-2-Mini` | `5703cc202c340ac1bfcaa761345d5fd4cfc1d21c` | Apache-2.0 | 26,388,646,440 logical (26,070,142,464 text + 318,256,128 vision; MTP in separate `mtp.safetensors`); stored pre-quantized NVFP4/MXFP8 (modelopt), 19.53 GB on disk |

Related repos confirmed in `Moissanite-Labs/glimmer` fetch manifest: INT4 variant `meta-models/Muse-Glimmer-1.5-30B-INT4` @ `a40eef9`, drafter `meta-models/Muse-Glimmer-1.5-30B-assistant` @ `f8417c1`. Architectures: Glimmer = `MuseGlimmerForConditionalGeneration` (`muse_glimmer`); Inkling = `Inkling2LoopForConditionalGeneration` (`inkling2_loop`).

Parameter cross-checks: Glimmer family sum equals the HF `safetensors` metadata total exactly (29,776,626,688). Inkling logical count reproduces the HF total exactly (24,461,180,928 expert + 1,927,217,664 BF16 + 247,848 F32 = 26,388,646,440) and the text-only 26.07B matches the `Moissanite-Labs/qing` (silqing) README figure.

## 2. Glimmer 1.5 tensor dimension audit (from 12 verified BF16 shard headers, 1,436 tensors)

ggml quantizes along ne0 = HF last dim (in-features). Text config: hidden 6656, intermediate 19968, 52 layers, 32 q heads / 2 kv heads, head_dim 128, vocab 202048.

| Family | HF shape [out, in] | ne0 | ne0 % 256 | ne0 % 64 | ne0 % 32 | Verdict |
|---|---|---|---|---|---|---|
| q_proj / o_proj / attn gate_proj | [4096, 6656] | 6656 | 0 | 0 | 0 | OK all quants |
| k_proj / v_proj | [256, 6656] | 6656 | 0 | 0 | 0 | OK all quants |
| mlp gate_proj / up_proj | [19968, 6656] | 6656 | 0 | 0 | 0 | OK all quants |
| mlp down_proj | [6656, 19968] | 19968 | 0 | 0 | 0 | OK all quants |
| embed_tokens / lm_head | [202048, 6656] | 6656 | 0 | 0 | 0 | OK (vocab rows 202048 % 256 = 64 is irrelevant; quant is row-wise along ne0) |
| norms (5 per layer + final) | [6656] | n/a | n/a | n/a | n/a | keep F32 |
| vision attn / mlp (mmproj) | [1536, 1536], [8960, 1536] | 1536 / 1536 | 0 | 0 | 0 | OK |
| vision patch_embedding (mmproj) | [1536, 1176] | 1176 | 152 | 24 | 24 | FALLBACK to F16; keep mmproj at F16/BF16 |

**Glimmer verdict: mod 256 ZERO_FALLBACK_OK, mod 64 OK, mod 32 OK for the entire text tower.** Every stock quant type including IQ1/IQ2/IQ3/Q2_K/Q3_K (QK_K = 256) is shape-compatible with zero fallback. Only the vision patch embedder (mmproj side file) needs F16.

## 3. Inkling 2 Mini tensor dimension audit (from verified 148 KB safetensors header, 1,244 tensors)

Text config: hidden 2304, intermediate 1152, 24 layers, 24 q heads / 8 kv heads, head_dim 128, 128 routed experts top-8, 12-layer loop core (L6..17) with 3 passes, rank-64 loop controllers. Converter orientation verified in `conversion/inkling2.py`: `w13 -> gate_up_proj` with ne0 = hidden = 2304; `w2 -> down_proj` with ne0 = intermediate = 1152.

| Family | HF shape | ne0 | ne0 % 256 | ne0 % 64 | ne0 % 32 | Verdict |
|---|---|---|---|---|---|---|
| wq_du / gate_attn | [3072, 2304] | 2304 | 0 | 0 | 0 | OK |
| wk_dv / wv_dv | [1024, 2304] | 2304 | 0 | 0 | 0 | OK |
| wo_ud | [2304, 3072] | 3072 | 0 | 0 | 0 | OK |
| wr_du | [384, 2304] | 2304 | 0 | 0 | 0 | OK |
| embed / unembed | [201024, 2304] | 2304 | 0 | 0 | 0 | OK |
| router mlp.gate | [128, 2304] | 2304 | 0 | 0 | 0 | OK |
| experts gate_up (w13), 24 layers, 16.31B params | [128, 2304, 2304] logical | 2304 | 0 | 0 | 0 | OK all quants |
| **experts down (w2), 24 layers, 8.15B params** | [128, 2304, 1152] logical | **1152** | **128** | 0 | 0 | **FALLBACK: all block-256 types (IQ1/IQ2/IQ3/IQ4_XS/Q2_K..Q6_K) demote to IQ4_NL (block 32)** |
| controllers down_weight | [64, 4608] | 4608 | 0 | 0 | 0 | OK |
| controllers forget/gain_weight | [2304, 64] | 64 | 64 | 0 | 0 | demotes to IQ4_NL under K targets (tiny, 28.3M params) |
| sconv/conv kernels, clip scales, rel projection | various tiny | 4..1024 | mixed | mixed | mixed | kept F32 by explicit b13578 quantize rules for INKLING2 |

**Inkling verdict: mod 256 FALLBACK_DETECTED** on the down-expert family (ne0 = 1152, 1152 % 256 = 128; affects 8.15B params = 31% of text params, all 24 layers). **mod 64 ZERO_FALLBACK_OK everywhere** (2304, 3072, 1152, 576, 1024, 4608, 384, 64 are all divisible by 64), so MLX `group_size=64` is clean for every matmul. mod 32 OK for all matmul dims.

## 4. Fallback mechanics (verified in local b13578 `llama-quant.cpp`, not assumed)

`tensor_type_fallback` checks `ne[0] % ggml_blck_size(type)` for every tensor with no expert exemption. Verified fallback table: IQ1_S/M, IQ2_XXS/XS/S, IQ3_XXS/S, IQ4_XS (block 256) -> IQ4_NL (QK4_NL = 32); Q2_K/Q3_K -> Q4_0; Q4_K -> Q5_0; Q5_K -> Q5_1; Q6_K -> Q8_0; still-incompatible -> F16. Fallbacks are logged as warnings, not silent, but they are automatic, so an `IQ2_XS` request on Inkling really produces down experts at IQ4_NL (4.5 bpw), which is exactly the Nemotron 1856/2688 failure mode. Consequence: Inkling's realistic sub-4-bit floor is dominated by 8.15B down-expert params pinned at 4.5 bpw = 4.59 GB minimum.

## 5. Stock llama.cpp architecture support: YES for both

- Local build: `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp` (release b13578, staged binaries in `bin/llama-b13578/`). Its `src/convert_hf_to_gguf.py` is byte-identical to `ggml-org/llama.cpp` master fetched live during this audit.
- Registry (upstream master `conversion/__init__.py`, verified live): `MuseGlimmerForConditionalGeneration -> muse_glimmer`; `Inkling2LoopForConditionalGeneration -> inkling2`.
- Runtime enums present upstream and locally: `LLM_ARCH_MUSE_GLIMMER` ("muse-glimmer"), `LLM_ARCH_INKLING2`, `LLM_ARCH_INKLING2_LOOP` ("inkling2_loop") in `llama-arch.cpp/.h`, `llama-model.cpp`, `llama-quant.cpp`.
- Live resolution test executed this session (zero-download): `get_model_class('MuseGlimmerForConditionalGeneration')` -> `MuseGlimmerModel` (arch 84); `get_model_class('Inkling2LoopForConditionalGeneration')` -> `Inkling2LoopModel` (arch 189).
- Inkling converter natively dequantizes the NVFP4/MXFP8 expert storage (`_repack_nvfp4_expert`, schemes `nvfp4_nearest`/`mxfp8_nearest`) and can even passthrough NVFP4 natively at `--outtype` GUESSED. It converts the text backbone only; vision and MTP tensors are skipped (logged warning). Glimmer converter provides `MuseGlimmerModel` (text), `MuseGlimmerVisionModel` (separate mmproj), `MuseGlimmerAssistantModel` (drafter).
- Caveat: Ollama and LM Studio only work if their bundled llama.cpp is new enough to carry these arch enums; verify the bundled build before promising out-of-the-box support there.

## 6. Footprint projections (text tower; KV at F16; 1 GB = 1e9 B, 1 GiB = 2^30 B)

KV cache per token: Glimmer 52 layers x 2 kv heads x 128 hd x 2 (K+V) x 2 B = 53,248 B/tok (4k = 208 MiB, 8k = 416 MiB; 39 of 52 layers are sliding-window 2048 so real usage is lower). Inkling 24 layers x 8 kv heads x 128 hd x 2 x 2 B = 98,304 B/tok (4k = 384 MiB, 8k = 768 MiB; loop passes reuse KV).

### Glimmer 1.5 (27.855B text params), full-model quants, zero fallback expected

| Quant | bpw | Weights | + KV 4k |
|---|---|---|---|
| IQ2_XXS | 2.0625 | 7.18 GB = 6.69 GiB | 6.89 GiB |
| IQ2_XS | 2.3125 | 8.05 GB = 7.50 GiB | 7.70 GiB |
| IQ2_S | 2.5 | 8.70 GB = 8.11 GiB | 8.31 GiB |
| IQ3_XXS | 3.0625 | 10.66 GB = 9.93 GiB | 10.13 GiB |
| IQ3_S | 3.4375 | 11.97 GB = 11.15 GiB | 11.35 GiB |
| IQ4_XS | 4.25 | 14.80 GB = 13.78 GiB | 13.98 GiB |
| IQ4_NL | 4.5 | 15.67 GB = 14.59 GiB | 14.79 GiB |
| Q4_K_M | 4.85 | 16.89 GB = 15.73 GiB | 15.93 GiB |

Mixed recipes: IQ2_XS everywhere + Q4_K attention spine = 9.46 GB = 8.81 GiB; IQ2_XS + Q6_K attention spine = 10.41 GB = 9.70 GiB.

### Inkling 2 Mini (26.07B text params), stock fallback applied to down experts

| Build | Weights | + KV 4k | Fits 8 GiB | Fits 10 GiB |
|---|---|---|---|---|
| IQ2_XS target (down demoted to IQ4_NL) | 9.77 GB = 9.09 GiB | 9.47 GiB | no | barely (with overhead, ~9.8 GiB) |
| IQ2_XXS target (down demoted to IQ4_NL) | 9.21 GB = 8.57 GiB | 8.95 GiB | no | yes, tight |
| IQ3_XXS target (down demoted to IQ4_NL) | 11.45 GB = 10.66 GiB | 11.04 GiB | no | no (12 GB tier) |
| IQ3_S target (down demoted to IQ4_NL) | 12.28 GB = 11.44 GiB | 11.82 GiB | no | no (12 GB tier) |
| Q4_K_M target (down demoted to Q5_0) | 16.47 GB = 15.34 GiB | 15.72 GiB | no | no (16 GB tier) |
| IQ4_NL full (no fallback) | 14.66 GB = 13.66 GiB | 14.04 GiB | no | no (16 GB tier) |
| Protected mix: gate_up IQ2_XS + down IQ4_NL + spine Q6_K | 10.62 GB = 9.89 GiB | 10.27 GiB | no | no (12 GB tier) |
| Experimental 8 GiB arm: gate_up IQ2_XS + down TQ2_0 (ternary, block 32, stock) + spine IQ3_S | 7.51 GB = 6.99 GiB | 7.37 GiB | yes, tight | yes |
| Native NVFP4 passthrough + BF16 spine | 17.17 GB = 15.99 GiB | 16.37 GiB | no | no |

### M1 Max MLX (group_size = 64 verified clean for both models)

| Model | MLX 4-bit g64 | MLX 6-bit g64 | MLX 8-bit g64 |
|---|---|---|---|
| Glimmer text | 15.67 GB = 14.59 GiB | 21.33 GB = 19.86 GiB | 29.60 GB = 27.56 GiB |
| Inkling text | 14.66 GB = 13.66 GiB | 19.96 GB = 18.59 GiB | 27.70 GB = 25.80 GiB |

All Glimmer text dims and all Inkling matmul dims are divisible by 64, so MLX group_size=64 needs no padding anywhere. (Glimmer vision patch embed ne0 = 1176 is the only exception; keep the vision tower at 8-bit or use group_size 32 for mmproj only.)

## 7. Prior Moissanite-Labs wins to carry forward (do not repeat mistakes)

1. `Moissanite-Labs/glimmer` (siliglimmer handoff): arbitrary-scale BF16 gauge arms FAILED Gate A (0.125 to 0.25 vs 0.02 threshold); only the power-of-two floor/ceil exact-scaling arm was independently reproduced (layers 0 and 3). Memory boundary table: even 2.125 bpw leaves under 1 GiB of an 8 GiB card for everything else. Its pinned llama.cpp commit `cd2112da` predates arch support; use b13578 instead. Lesson: ship nonidentity and changed-element counts with every gauge claim.
2. `Moissanite-Labs/quant` (siliquant): G1..G4 exact zero-drift gauge group (BF16-compensated RMSNorm folding, half-split RoPE Q<->K pair scaling, O(d_h) Walsh-Hadamard + D_v head gauge), Pareto-Lagrangian per-tensor BPW optimizer with fail-closed 16-bit critical-layer pinning, imatrix calibration discipline, PC-WSC `H_a` spectral invariance lessons (`Moissanite-Labs/pc-wsc`, private). Lesson: prefer stock GGUF containers for flagships; the custom `.slqi`/`.slqw` wire formats were the oversized-custom-format mistake to not repeat for stock-compatible targets.
3. `Moissanite-Labs/qing` / silqing (Inkling 2 Mini): asymmetric sensitivity study falsified 2-bit early layers (+0.2104 WikiText-2 NLL) while a -30.76% footprint arm passed (Passkey 40/40, +0.0648 GSM8K NLL vs matched-byte null); loop-core W_o (L6..17, 168 tensors) needed a BF16 mantissa split (a_hi + a_mid + a_lo) parity cure; quantized KV ring H_8 x Had.16.3 at 3bK/3bV (3.0625 bpw) packs 32K KV into 226.62 MiB; 5.35B active params at K=3. lpi60b: control-plane-only REM stays safe but caps suppression; routers are sensitive; the $0 Schmitt-PAC controller cut live stalls 15.0% -> 5.0%.
4. lpi258 Nemotron cascade3: never trust silent fallback; read `tensor_type_fallback` warnings; keep build scripts fail-closed skeletons until each stage is proven.

## 8. Go / no-go build recipes

### #2 Glimmer 1.5: GO

- RTX 3080 8 GiB: full-model **IQ2_XS with imatrix** (7.50 GiB weights + 0.20 GiB KV at 4k + ~0.3 GiB overhead = ~8.0 GiB, tight but fits; use IQ2_XXS at 6.69 GiB if comfort is required). All shapes are mod-256 clean so nothing falls back.
- RTX 3080 10 GiB: **IQ2_XS + Q4_K attention spine** (8.81 GiB) or full **IQ2_S** (8.11 GiB), 4k to 8k context.
- M1 Max: **MLX 4-bit group_size=64** (14.59 GiB) or 6-bit (19.86 GiB) on 32/64 GB unified memory.
- Naming: `Muse-Glimmer-1.5-30B-IQ2XS-mlabs` (no `sili-` prefix). Vision via separate mmproj at F16; assistant drafter `meta-models/Muse-Glimmer-1.5-30B-assistant` converts via `MuseGlimmerAssistantModel`.

### #3 Inkling 2 Mini: CONDITIONAL GO (stock), with an honest VRAM tier statement

- Stock llama.cpp cannot put this model in 8 GiB at any quality-sane quant: the down-expert mod-256 fallback pins 8.15B params at IQ4_NL 4.5 bpw (4.59 GB floor). Best stock 10 GiB build: **IQ2_XS target with imatrix, accepting the automatic down-expert demotion to IQ4_NL** (9.09 GiB weights + 0.38 GiB KV 4k + overhead = ~9.8 GiB, fits 10 GiB barely). Protected variant (spine Q6_K) needs the 12 GiB tier (10.27 GiB + KV).
- Experimental 8 GiB arm (gate_up IQ2_XS + down experts TQ2_0 ternary + spine IQ3_S, 6.99 GiB) exists on paper but carries high quality risk given the silqing 2-bit falsification; preregister it before running.
- M1 Max: **MLX 4-bit group_size=64** (13.66 GiB), clean on every matmul dim; native NVFP4 passthrough GGUF (15.99 GiB) is also stock-runnable on 24/32 GB Apple Silicon.
- Naming: `Inkling-2-Mini-IQ2XS-mixed-mlabs`. Carry forward the silqing lessons: protect loop-core W_o and routers, use imatrix calibrated on disjoint data, keep the Schmitt-PAC stall controller as a $0-GPU companion.

## 9. Exact next commands (zero-download verification first)

Architecture resolution proof (already executed successfully this session):

```bash
timeout 180 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -c "
import sys
sys.path.insert(0, '[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src')
from conversion import get_model_class
print(get_model_class('MuseGlimmerForConditionalGeneration').__name__)
print(get_model_class('Inkling2LoopForConditionalGeneration').__name__)
"
```

Then, for Glimmer (weights already partly cached per the glimmer repo handoff; verify cache first, download only on explicit go):

```bash
hf cache verify meta-models/Muse-Glimmer-1.5-30B --revision 4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa
# then convert text tower with the b13578 converter, outtype bf16, then llama-imatrix + llama-quantize IQ2_XS
```

For Inkling, first dry-run the converter's NVFP4 dequant path on the already-fetched header metadata before committing to the 19.5 GB download; confirm the down-expert demotion warnings appear exactly as predicted (ne0 1152 not divisible by 256) so the fallback is measured, not discovered late.

## Appendix: evidence files (this session, scratch only)

- `opt3_meta/glimmer_hf_api.json`, `opt3_meta/inkling_hf_api.json` (HF API records with `safetensors` parameter metadata)
- `opt3_meta/glimmer_config_live.json`, `opt3_meta/inkling_config_live.json` (live config.json; Inkling live copy byte-matches local `scratch/w34_inkling_base_config.json`)
- `opt3_meta/glimmer_headers/shard01..12.json` (verified BF16 shard headers from `Moissanite-Labs/glimmer`)
- `opt3_meta/inkling_header.json` (148,408-byte safetensors header fetched via HTTP Range; all 1,244 tensor shapes/dtypes)
- `opt3_meta/inkling_index.json` (model.safetensors.index.json, 1,244 entries)
- `opt3_meta/upstream_convert.py`, `opt3_meta/upstream_conv_init.py` (ggml-org/llama.cpp master files fetched live; convert script byte-identical to local b13578)
- `opt3_meta/family_counts.json` (per-family parameter counts used for all projections)
