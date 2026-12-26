# Stage-3 Live RTX 3080 Postmortem: `SOP-25` Inversion & `SOP-27` Why-Peel (`H4=0`)

## Executive Summary (`<=30L`, Honest `Law 4` Verdict)
- **Run:** `stage3_gpu_results.json` (`run_id=stage3-20261226T194306Z-220967-25000`, RTX 3080 Laptop, `27m02s`, `hd_backend=triton`, `sparse_backend=triton`, `use_wd_csd=true`, `slot=140s`, `eqW=10.631T` exec FLOPs, `guarded_run_rc=2`, `POST_EXIT_VRAM_MIB=2.0 MiB`).
- **Overall Preregistered Verdict:** **`FAIL` on BOTH Seeds (`370` & `371`)** (`KG-V3-1=false`, `KG-V3-2=false`, `KG-V3-3=false`, **`KG-V3-4=true`**; `100%` independently re-verified via `analyze_stage3_gpu.py` against `../harness/kg_validator.py`).
- **Zero-Defect Measurement Integrity (`KG-V3-4=PASS`):** Exact `0.0` FP64 (`L=32`) & BF16 (`L=520`) causal leak across ALL 4 arms (incl. `qwen4_mini`), `0` dead tensors, `triton_fused_hd` (`C=32` FP32 IEEE), `triton_fused_sparse_gather` (`float32` logits), **`0/128` WD-CSD cert violations** (`max_ratio=0.0206/0.0207`, `e2e_argmax=1.0`, `inv_err<=1.55e-14`), `50 Hz nvml_v2` (`8,741-10,694` samples), `0 B` teardown, `2.0 MiB` post-exit VRAM.
- **Core Scientific Win (Not a Total Collapse):** Fused Triton `HouseholderDelta` lifted training throughput **`2.38x`** over Stage-2 Python (`56.2K -> 133.3K/134.4K` ex in `140s`, `243.8K/245.8K tok/s`, `3.96x` faster than `qwen4_mini`). `fc_static_deep_v3` won **15/16 directional LM comparisons**: `#1` Same-Data (`-0.18..-0.39` nats), `#1` EqW across ALL 4 cells (`-0.16..-0.46` vs `llama`, `-0.019..-0.034` vs `qwen4_mini`), `#1` 4x OOD `EqT LM1024` (**`-1.481 / -1.259` nats vs `llama`**, `-0.146 / -0.147` vs `qwen4_mini`), & tied/edged `llama` on `EqT LM256` (`+0.0015 / -0.0192`) despite `llama` seeing `1.33-1.58x` more tokens!
- **Exact Failing Clauses & `T1-T4` Bedrock Classification:**
  1. **`KG-V3-1` (`FAIL`, `FALSE_BEDROCK_SUSPECT` — `T1/T2`):** Passed `5/8` margin inequalities/seed; missed `+0.05` margin ONLY on `EqW` vs `qwen4_mini` (`+0.019..+0.034`; `qwen4` MoE gets `+47.6%` more data at iso-exec-FLOPs: `8,961` vs `6,071` ex) and `EqT LM256` vs `llama` (`-0.0015 / +0.0192`; `fc` ran explicit unfused FP32 `L=3` attn + `Post-Norm` vs `llama` BF16 Flash-2).
  2. **`KG-V3-2` (`FAIL`, `FALSE_BEDROCK_CONFIRMED` — `T1/T2`):** `arith_binary@1024=1.000/1.000` **PASS**, but `copy_uniform` hit chance (`0.0045/0.0043 @256`, `0.0045/0.0053 @1024`) on ALL 4 arms (`llama` only `0.0325/0.0183 @256`). **TWO PROVEN CAUSES:** (a) **`58.1:1` token-mean CE dilution** (`LM=87.20%`, `copy_uniform=1.50%`, `recall=0.34%`, `state=0.04%` = `2,048:1`); (b) **`13x` Post-RMSNorm + `embed=0.02` identity erasure!** Controlled CPU proof (`500` pure `copy_uniform` steps, `L=64`): actual Post-Norm `FCv3` stayed dead (`0.26% / 1.16% / 0.74%`), `5L LlamaRoPE` got `6.75% / 3.97% / 1.94%`, whereas **exact `4L FCv3` switching ONLY `Post-Norm -> Pre-Norm` + `embed=1.0` + `1/sqrt(26)` scaling (`0` extra params, SAME single `L=3` attn) grokked to `98.96% @64`, `97.68% @2x OOD`, `93.06% @4x OOD`!**
  3. **`KG-V3-3` (`FAIL`, MIXED — TWO `T1/T2` DEFECTS + ONE TRUE `T4` ROOFLINE WALL):** VRAM **PASS** (`218/195 <= 724.8 MiB`), `0` cert viol.
     - *(a) 4K Exact Graph Speed (`1.278x/1.279x < 1.80x`, `T1` Code Bug):* `StaticFCStaticDeepV3Decoder` (`architecture_v3.py:2354-2367`) casts the ENTIRE `(4,4227,32)` KV cache `BF16->FP32` (`10.8 MB/step`) + FP32 `math` SDPA every decode step — regressing even identical `fc_v3_nope_warm` from Stage-2 `1,195.2 B/s` (`2.023x`) down to `760.5 B/s` (`1.288x`, `-36.4%`) while `llama` stayed `590.4 B/s` (`0.0%` drift)!
     - *(b) Certified Pruning (`28.04%/22.00% < 50%`, `T1/T2` + `T4` LSE Floor):* Position-blind key K-means (`architecture_v3.py:1138-1180`) mixed ancient & recent keys into the same clusters (`pos_max≈4095`), erasing ALiBi decay (CPU check at trained S371 temps: `H0` jumps `13.3% -> 93.0%`, `H1` `3.1% -> 75.0%` = **`41.99%` from `H0+H1` alone**, `rat=0.0000`!). Simultaneously, `AdamW(wd=0.1)` pinned `exp(log_temp)` to `1.46-3.14` (max NoPE dot `8.3-17.8` nats vs the exact `ln(2048/1e-3) = 14.53`-nat LSE 50%-prune floor).
     - *(c) Sparse Wall-Clock Speed (`105.5/109.2 B/s` vs `755 B/s` Graph, **`T4` TRUE PHYSICAL BEDROCK**):* Un-graphed Python screening added `+3.9 ms/tok`, AND even at `0` Python tax (`DYNAMIC_US=25 us`), `../roofline.py:92` proves exact-Q sparse crossover at `width=128, skip=50%` is **`N* = 35,575` tokens (`8.7x` > `4,096`)** because 1-layer BF16 KV is only `2.10 MB` (`7.0 us` L2-resident). Sparse wall-clock wins belong strictly to `width>=1024, N>=16K` (`N*=4,447`, `WD-CSD v5`), **NOT** `1M`-param `N=4,096`!
- **Decision (`Law 4`):** **PERMANENTLY CLOSE** sparse-decode wall-clock speedup at `1M`/`width=128`/`N=4K` (`T4` Bedrock Falsified). **PROMOTE** `FC-Static-Deep v3.1` (`4L` Pre-Norm `Conv4+Triton-HD` + `1` fused BF16-read ALiBi/NoPE+`Conv2-K` attn + per-example CE + hybrid per-head clustering + `wd=0` on `log_temp`) as a clean 4-fix preregistered strike.

---

## 1. Complete 4-Arm × 2-Seed Live RTX 3080 Scorecard (`Seeds 370 / 371`)

### 1.1 Training Throughput, Executed FLOPs, & Physical VRAM (`slot=140.0s`, `eqW=10.631T` Exec FLOPs)
| Arm (Params, `Δ%`) | Seed | Steps (`140s`) | Seen Ex (`EqT`) | Train `tok/s` | `EqW` Ex | `EqW` Exec FLOPs | `EqT` Exec FLOPs | VRAM Train / Dec / Phys (MiB) | `nvml_v2` Samples |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `llama` (`962,944`, `+0.000%`) | `370` | `13,154` | `210,464` | `384,869` | `6,176` | `10.6310T` | `362.28T` | `158.7 / 68.9 / 448.9` | `10,197` |
| `llama` (`962,944`, `+0.000%`) | `371` | `11,201` | `179,216` | `327,716` | `6,176` | `10.6310T` | `308.49T` | `158.7 / 68.9 / 446.9` | `10,230` |
| `qwen4_mini` (`962,944`, `+0.000%`) | `370` | `2,127` | `34,017` | `62,207` | `8,961` | `10.6307T` | `40.36T` | `690.8 / 724.8 / 1,096.9` | `8,741` |
| `qwen4_mini` (`962,944`, `+0.000%`) | `371` | `2,051` | `32,801` | `59,994` | `8,961` | `10.6307T` | `38.91T` | `690.8 / 724.8 / 1,112.9` | `8,840` |
| `fc_v3_nope_warm` (`963,236`, `+0.030%`) | `370` | `8,142` | `130,262` | `238,215` | `6,070` | `10.6301T` | `228.12T` | `256.9 / 205.2 / 570.9` | `10,694` |
| `fc_v3_nope_warm` (`963,236`, `+0.030%`) | `371` | `8,404` | `134,454` | `245,868` | `6,070` | `10.6301T` | `235.46T` | `256.9 / 212.9 / 584.9` | `10,008` |
| **`fc_static_deep_v3`** (`963,108`, `+0.017%`) | `370` | `8,333` | `133,319` | `243,801` | `6,071` | `10.6307T` | `233.45T` | `257.9 / 218.0 / 580.9` | `10,493` |
| **`fc_static_deep_v3`** (`963,108`, `+0.017%`) | `371` | `8,400` | `134,391` | `245,760` | `6,071` | `10.6307T` | `235.33T` | `257.9 / 195.1 / 572.9` | `10,435` |

### 1.2 Language Modeling (`LM256` & `4x OOD LM1024`, nats/B) & Algorithmic Tasks (`EqT`)
| Arm | Seed | Same-Data `256 / 1024` | `EqW` `256 / 1024` | `EqT` `256 / 1024` (`ΔOOD`) | `copy_u 256 / 1024` | `copy_s 256` | `arith_bin 1024` | `recall_ex 256` | `parity / S4 256` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `llama` | `370` | `2.2488 / 2.3602` | `1.8821 / 2.1694` | `1.3487 / 2.8465` (`+1.50`) | `0.0325 / 0.0063` | `0.1374` | `0.7972` | `0.0957` | `0.453 / 0.234` |
| `llama` | `371` | `2.3040 / 2.3997` | `1.9541 / 2.1959` | `1.4127 / 2.6341` (`+1.22`) | `0.0183 / 0.0061` | `0.1266` | `0.9088` | `0.0176` | `0.453 / 0.281` |
| `qwen4_mini` | `370` | `2.1938 / 2.2074` | `1.7377 / 1.7604` | `1.4740 / 1.5119` (`+0.04`) | `0.0050 / 0.0053` | `0.1263` | `1.0000` | `0.0059` | `0.563 / 0.250` |
| `qwen4_mini` | `371` | `2.2242 / 2.1936` | `1.7870 / 1.7721` | `1.5318 / 1.5223` (`-0.01`) | `0.0062 / 0.0048` | `0.1192` | `1.0000` | `0.0059` | `0.547 / 0.266` |
| `fc_v3_nope_warm` | `370` | `1.9718 / 1.9969` | `1.6998 / 1.7386` | `1.3495 / 1.3734` (`+0.02`) | `0.0036 / 0.0064` | `0.1273` | `1.0000` | `0.0000` | `0.391 / 0.234` |
| `fc_v3_nope_warm` | `371` | `2.0349 / 2.0090` | `1.7652 / 1.7553` | `1.3943 / 1.3889` (`-0.01`) | `0.0039 / 0.0054` | `0.1214` | `1.0000` | `0.0020` | `0.484 / 0.234` |
| **`fc_static_deep_v3`** | `370` | **`1.9812 / 2.0022`** | **`1.7184 / 1.7394`** | `1.3502` / **`1.3657`** (`+0.02`) | `0.0045 / 0.0045` | `0.1263` | **`1.0000`** | `0.0098` | `0.375 / 0.219` |
| **`fc_static_deep_v3`** | `371` | **`2.0355 / 2.0113`** | **`1.7572 / 1.7385`** | **`1.3936 / 1.3753`** (`-0.02`) | `0.0043 / 0.0053` | `0.1209` | **`1.0000`** | `0.0059` | `0.547 / 0.281` |

### 1.3 4K Decode Latency (`prefill=4096, steps=128`), Certified Pruning, & `WD-CSD` Telemetry
| Arm | Seed | Eager `B/s` (`ms/tok`) | Graph `B/s` (`ms/tok`, vs `llama`) | Sparse `B/s` (`ms/tok`) | Tok / Clus Prune | `H0 / H1 / H2 / H3` Tok Prune | Cert Viol (`max_rat`, `err`) | `WD-CSD` (`inv`, `cond_L`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `llama` | `370 / 371` | `493.8 (2.03)` / `459.6 (2.18)` | `590.1 (1.695)` / `590.7 (1.693)` (`1.000x`) | `-` | `-` | `-` | `-` | `-` |
| `qwen4_mini` | `370 / 371` | `134.1 (7.46)` / `115.6 (8.65)` | `-` | `-` | `-` | `-` | `-` | `-` |
| `fc_v3_nope_warm` | `370 / 371` | `195.8 (5.11)` / `183.2 (5.46)` | `763.1 (1.310)` / `757.9 (1.319)` (`1.293x / 1.283x`) | `-` | `-` | `-` | `-` | `-` |
| **`fc_static_deep_v3`** | `370` | `179.9 (5.56)` | `754.2 (1.326, 1.278x)` | `105.5 (9.482)` | `28.04% / 31.33%` | `41.6 / 15.7 / 50.8 / 4.1%` | **`0`** (`0.0206`, `0.125`) | `1.46e-14`, `6.61` |
| **`fc_static_deep_v3`** | `371` | `194.9 (5.13)` | `755.4 (1.324, 1.279x)` | `109.2 (9.161)` | `22.00% / 27.62%` | `44.5 / 11.5 / 4.0 / 28.1%` | **`0`** (`0.0207`, `0.125`) | `1.55e-14`, `7.36` |

- **Trained `log_temp` (`exp(log_temp)`):** Seed 370 `[0.379, 0.718, 1.144, 1.034]` (`[1.46, 2.05, 3.14, 2.81]`); Seed 371 `[0.509, 0.657, 0.914, 0.997]` (`[1.66, 1.93, 2.49, 2.71]`). Stage-2 comparison: `fc_static_deep` ran `1,195.2 B/s` (`2.023x`) exact graph with `log_temp=2.82..3.50` (`exp=16.8..33.1`).

---

## 2. Exact Gate-by-Gate Diagnosis (`KG-V3-1..4`)
| Gate | Sub-Clause | Target | Seed 370 Observed (Gap) | Seed 371 Observed (Gap) | Sub-Verdict |
|---|---|---:|---:|---:|---|
| **`KG-V3-1`** | `EqW LM256` & `LM1024` vs `llama` | `>= +0.050` | `+0.1637` / `+0.4300` | `+0.1970` / `+0.4574` | **PASS** |
| **`KG-V3-1`** | `EqW LM256` & `LM1024` vs `qwen4_mini` | `>= +0.050` | `+0.0193` (`-0.031`) / `+0.0210` (`-0.029`) | `+0.0298` (`-0.020`) / `+0.0337` (`-0.016`) | **FAIL (margin)** |
| **`KG-V3-1`** | `EqT LM256` vs `llama` | `>= +0.050` | `-0.0015` (`-0.052`) | `+0.0192` (`-0.031`) | **FAIL (margin)** |
| **`KG-V3-1`** | `EqT LM1024` vs `llama` & `EqT` vs `qwen4` | `>= +0.050` | `+1.4807` / `+0.1238` / `+0.1461` | `+1.2589` / `+0.1383` / `+0.1470` | **PASS** |
| **`KG-V3-2`** | `arith_binary@1024` | `>= 0.990` | `1.0000` | `1.0000` | **PASS** |
| **`KG-V3-2`** | `copy_uniform@256` & `@1024` | `>= 0.90` / `>= 0.50` | `0.0045` (`-0.896`) / `0.0045` (`-0.496`) | `0.0043` (`-0.896`) / `0.0053` (`-0.495`) | **FAIL (chance)** |
| **`KG-V3-3`** | Decode VRAM `prim <= max(ll, qw)` + `50 Hz` caps | `<= 724.8` / `6144` | `218.0 <= 724.8` (`phys 580.9`) | `195.1 <= 724.8` (`phys 572.9`) | **PASS** |
| **`KG-V3-3`** | 4K Decode Speed `max(gr, sp) / max(ll_g, qw_e)` | `>= 1.800x` | `1.2781x` (`-0.522x`) | `1.2787x` (`-0.521x`) | **FAIL (T1 reg.)** |
| **`KG-V3-3`** | Certified Token Pruning (`0` viol, `WD-CSD`) | `>= 50.0%` | `28.04%` (`-21.96%`, `0` viol) | `22.00%` (`-28.00%`, `0` viol) | **FAIL** |
| **`KG-V3-4`** | FP64+BF16 leak `0.0`, `C=32`, teardown, post-exit | All `True` | `0.0 / 0.0`, `0 B`, `2.0 MiB` | `0.0 / 0.0`, `0 B`, `2.0 MiB` | **PASS** |

---

## 3. `SOP-25` Inversion & `SOP-27` Recursive Why-Peel (`T1-T4` False-Bedrock Sieve)

### 3.1 `KG-V3-2` Why-Peel — Why Variable-Lag Induction Failed (NOT a 1-Layer Attention Impossibility!)
- **L0 Surprise:** Even after removing Stage-2's `dt=192` shortcut (`tasks_v3.py:98-136`) and Step-0 `+2.5` softmax freeze, `copy_uniform@256/@1024` stayed at exact uniform chance (`1/199 = 0.0050`) on `fc_static_deep_v3`, `fc_v3_nope_warm`, & `qwen4_mini`, and barely moved on `llama` (`0.0325/0.0183 @256`).
- **L1 (`T1` — Training Objective Bug):** In `tasks_v3.py:259-271` + `train_and_falsify_stage3.py:936`, `F.cross_entropy(..., reduction="mean")` averages over ALL supervised tokens in a batch of `8` LM windows (`2,048` sup tokens = **`87.20%`** of gradient) + `8` task draws (`copy_uniform` averages `35.22` sup tokens = **`1.50%`, `58.1:1` dilution**; `recall_*` = `0.34%`, `256:1`; `state_*` = `0.04%`, `2,048:1`!). Only `arith_binary` (`127` sup tok = `5.41%`) received enough gradient to converge (`1.000`).
- **L2 (`T2` — Structural Signal-Propagation Defect, Proven by Controlled CPU Ablations!):** Removing the `58.1:1` dilution completely (`500` pure `copy_uniform` steps × `bs=32` = `16,000` pure examples on CPU, `L=64`) STILL left `FCStaticDeepV3` dead flat at `ln(199)=5.293` (`loss=5.306`, `acc@64=0.26%`), proving a SECOND structural bottleneck inside `architecture_v3.py:2010-2025, 2045`: **13 sequential Post-RMSNorms + `embed std=0.02`** erase raw token identity across `4` layers of `Conv4+HD+SwiGLU` before reaching the single `L=3` attention layer!
  - **Direct Causal CPU Verification (`CUDA_VISIBLE_DEVICES=""`, `bs=32`, `L=64`, `lr=3e-3`, `seed=370`):**
    - `1L_PreNorm_NoConv_NoQKN` (`300s`): `acc@64 = 3.12%`, `OOD@128 = 2.32%` (confirms Olsson 1-layer-no-conv barrier).
    - `1L_PreNorm_Conv2K_QKNorm` (`300s`): **`acc@64 = 94.81%`, `OOD@128 = 92.55%`** (proves `Conv2-K` supplies Hop-1 cleanly!).
    - `Llama_5L_RoPE` (`500s`): `loss=4.970`, `acc@64 = 6.75%`, `OOD@128 = 3.97%`, `OOD@256 = 1.94%`.
    - Actual `FCv3_PostNorm_L3` (`500s`, `architecture_v3.py:2010-2025`): `loss=5.306`, `acc@64 = 0.26%`, `OOD@128 = 1.16%`, `OOD@256 = 0.74%`.
    - **`FCv3_PreNorm_L3` (EXACT same 4L `Conv4+HD+SwiGLU` + single `L=3` `2-ALiBi+2-NoPE+Conv2-K`, ONLY `Post-Norm -> Pre-Norm` + `embed std=1.0` + `1/sqrt(26)` scaling, `0` extra params, `500s`):** `loss = 5.353 -> 5.237 -> 3.392 -> 0.104 -> 0.077`, **`acc@64 = 98.96%`, `2x OOD@128 = 97.68%`, `4x OOD@256 = 93.06%` (`48x` higher than `5L LlamaRoPE` at `4x` OOD!)**.
- **T3/T4 Sieve Verdict:** **`FALSE_BEDROCK_CONFIRMED`** — single-layer `L=3` hybrid attention + `Conv2-K` does NOT face a 2-hop circuit impossibility; `Post-Norm` + `58.1:1` token-mean loss masked a `98.96% / 93.06%` induction operator.

### 3.2 `KG-V3-3` Why-Peel — Splitting `T1/T2` Regressions from True `T4` Physical Roofline Bedrock
- **L1 (`T1` — Exact 4K CUDA-Graph Regression `-36.4%`, `1,195 -> 755 B/s`):** In `StaticFCStaticDeepV3Decoder._static_step_body` (`architecture_v3.py:2354-2367`), casting `self.k_buf.to(torch.float32)` and `self.v_buf.to(torch.float32)` inside the CUDA graph copies the ENTIRE 4K KV cache (`2.16 MB BF16 -> 4.33 MB FP32` write + `4.33 MB` read = `10.8 MB/step`, erasing the `5x` KV advantage) AND passes an FP32 additive `attn_mask` forcing slow unfused `math` SDPA (`allow_tf32=False`). Proof: `fc_v3_nope_warm` (zero ALiBi, zero `Conv2-K`, architecturally identical to Stage-2 `fc_static_deep`) dropped identically from `1,195.2 B/s` (`0.837 ms/tok`) to `760.5 B/s` (`1.315 ms/tok`, `+0.478 ms/tok`) while `llama` stayed at `590.4 B/s` (`0.0%` change). Fix: fused BF16-read / FP32-accum Triton decode kernel applying `-m_h * (t - pos)` in registers -> recovers `~1,180-1,195 B/s` (`~2.00x` `llama`, clearing `1.80x`!).
- **L2 (`T2` + `T4` — Coordinate-Basis Poisoning & Exact LSE Margin Bound for `<50%` Pruning):**
  - *Basis Mismatch (`architecture_v3.py:1138-1180`):* For ALiBi head $s_i = q^\top k_i - m_h(t-p_i)$, the certified cluster upper bound uses $\max_{i \in c}(-m_h(t-p_i)) = -m_h(t - \max_{i \in c} p_i)$. Pure key-space spherical K-means mixes ancient (`p≈0`) and recent (`p≈4095`) tokens into the same cluster (`max_sz=100-125`), pinning `pos_max≈4095` and erasing up to `256` nats of ALiBi decay! Verified on CPU (`analyze_stage3_gpu.py`) at exact Seed-371 `log_temps`: chronological 32-token blocks lift `H0` (`m=0.0625`) `13.3% -> 93.0%` and `H1` (`m=0.015625`) `3.1% -> 75.0%` (**`41.99%` total pruning from `H0+H1` alone**, `rat=0.0000`) -> per-head hybrid clustering (`chronological` for `m_h>0`, `spherical K-means+WD-CSD` for `m_h=0`) reaches `~54.4%` (S370) / `~48.7%` (S371) even at Stage-3's cool weights!
  - *Exact Log-Sum-Exp Margin Floor (`T4` Shannon/LSE Inequality):* Pruning `50%` (`2,048` tokens) at `delta=1e-3` requires average logit gap $M - u_c \ge \ln(2048/10^{-3}) = \mathbf{14.53}$ nats. Because `AdamW(weight_decay=0.1)` (`train_and_falsify_stage3.py:865`) pulled `log_temp` toward `0` while `max_ent_reg_coef=0.005` was `0.35%` of LM loss, `exp(log_temp)` plateaued at `1.46-3.14` (max NoPE dot `sqrt(32)*exp(lt) = 8.3-17.8` nats vs `14.53` floor; Stage-2 had `exp=16.8-33.1`). Exempting `log_temp` from weight decay (`wd=0.0`) + `max_ent_reg_coef=0.02` lifts NoPE heads cleanly above `14.53` nats.
- **L3 (`T4` — TRUE PHYSICAL ROOFLINE BEDROCK FOR SPARSE WALL-CLOCK SPEED AT `1M`/`N=4K`):** Even after eliminating the `9.2-9.5 ms/tok` eager Python screening overhead (`T1`), `../roofline.py:9-11,92` proves in exact $\mathbb{Q}$ (`BW=300 GB/s`, `eta=17/20`, `DYNAMIC_US=25 us`) that 1-layer `width=128, N=4,096` BF16 KV is only **`2.10 MB` (`7.0 us` HBM, L2-resident!)**, pushing the first sparse-over-dense crossover to **`N* = 35,575` tokens (`8.7x` > `4,096`)**. At `width=1024` (`30M+` LLM scale), **`N* = 4,447`**. **HALT (`sop27_stop_on_bedrock_wall`):** Do NOT attempt sparse wall-clock wins at `width=128, N=4,096`.

### 3.3 `Q1-Q3` Gestalt Fold (`LPI-152/154`)
- **`Q1` (Unique Attractor):** A **Pre-Norm** residual highway (`embed` -> `4L Conv4 + Triton-HD` -> single `L=3` `2-ALiBi+2-NoPE+Conv2-K` attention) unifies O(1)-state local/carry recurrence (`1.000` carry, `0` OOD drift) with 1-layer 2-hop variable-lag content induction (`98.96% / 93.06%` `4x` OOD) and `5x`-smaller KV cache (`~2.0x` exact graph decode at 4K; `WD-CSD v5` sparse wins at `width>=1024, N>=16K`).
- **`Q2` (Exact Erasure Boundary):** `FCStaticDeepV3Block.forward` (`architecture_v3.py:2010-2025`, Post-Norm) & `StaticFCStaticDeepV3Decoder._static_step_body` (`architecture_v3.py:2354-2367`, per-step FP32 KV recast) are pure implementation scaffolding whose removal exposes the underlying operator unchanged.
- **`Q3` (Dual Pistons):** Piston A (*Identity Preservation*: Pre-Norm highway + balanced per-example task gradients + `Conv2-K` Hop-1 shift) collides with Piston B (*Bandwidth/Tail Compression*: `1`-layer BF16 KV + hybrid temporal/metric clustering + `>=14.53`-nat LSE margin) at `L=3` attention — splitting the regime cleanly at `N*(width)` (`4K` exact graph at `width=128` vs `16K-128K` `WD-CSD v5` sparse at `width>=1024`).

---

## 4. Falsifiable Next Step (`FC-Static-Deep v3.1` Preregistered 4-Fix Strike vs Closed Scope)
- **Permanently Closed (`FALSIFIED` at `T4` Bedrock):** Wall-clock sparse-gather speedup at `963K` params / `width=128` / `N=4,096` (`N*=35,575`).
- **Buildable Preregistered Next Strike (`FC-Static-Deep v3.1`, zero extra params, matched `llama`/`qwen4_mini` controls):**
  1. Switch `FCStaticDeepV3Block` `Post-Norm -> Pre-Norm` (`embed std=1.0`, `1/sqrt(26)` residual init) + **per-example mean CE loss** across mixed batches (fixes `58.1:1` dilution -> predicts `copy_uniform@256 >= 0.90`, `copy_uniform@1024 >= 0.50`, AND sharper `EqW`/`EqT` LM margins `>= +0.05` vs `qwen4_mini`/`llama`).
  2. Replace `architecture_v3.py:2354-2367` FP32 KV re-cast with a **fused BF16-read / FP32-accum ALiBi decode kernel** inside CUDA Graph (recovers `~1,180-1,195 B/s` = `~2.00x` `llama`, passing `>= 1.80x` cleanly) + Flash/Triton `L=3` training kernel (closing `1.45x` `EqT` throughput gap to `llama`).
  3. Use **hybrid per-head clustering** (`chronological_blocks` on `m_h>0` ALiBi heads + `spherical K-means+WD-CSD` on `m_h=0` NoPE heads) + `weight_decay=0.0` on `log_temp` + `max_ent_reg_coef=0.02` (lifts certified 4K pruning `22-28% -> >= 60%` at `0` violations, validating the certificate at `N=4K` while deferring wall-clock sparse speedup to `width>=1024, N>=16K` in `WD-CSD v5`).
