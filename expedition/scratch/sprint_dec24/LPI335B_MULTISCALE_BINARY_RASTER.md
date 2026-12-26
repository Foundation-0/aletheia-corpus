# LPI-335b · Multi-Scale Binary `0`/`1` Temporal Register Falsification (`KG-335E`)

**24 December 2026 · `binary-raster-multiscale` · Local CPU-only · `$0.00` Cloud Spend · Strict `H4` · R4 3-Mode Clean (0 Bare Asserts)**

> **Executive Verdict.** Generalizing EIM-1's dot-based temporal register into a binary `0` (silence) / `1` (firing) bitfield **succeeds selectively where binary temporal block-aggregation suppresses lexical jitter or skips contiguous silence**, and **fails cleanly wherever software masks fight hardware work-conserving schedulers, non-bandlimited single-token discontinuities, or stateless interior MLP layers**. Specifically, on real 28-layer cached `Qwen2.5-1.5B` (`T = 512`: `128 Code-1 + 128 Prose + 128 Math + 128 Code-2`, overall PPL `10.86`) and exact Hopper `H200` (`P = 132` SMs) `G6` `split_K` geometry:
> 1. **PROMOTE** **Windowed 8-token `WBR-8` `XOR` Regime-Boundary Piano Roll + `TWCR-v1` Wire Schema (`Level 4(ii)`)** (`0.9977` exact domain-boundary ROC-AUC, `0.9574` $\pm 3$-window AUC, crushing FP32 residual-norm `0.5110` and full FP32 8-token windowed cosine `0.8466`, `53.47x` wire compression at `146.63 B/tok` with `0` bit errors).
> 2. **PROMOTE (Exact-Bound Trace) / MODIFY (Online Causal Non-Local)** **Dyadic Temporal `OR`-Mipmap `1 -> 8 -> 64 -> 512` (`Level 4(i)`)** (`0` exact false skips, `6.39x` per-Q-head / `3.90x` GQA-KV-head `uint8` speedup at $\tau = 0.01$, beating Astra's row-preserving null `30/30` seeds by `1.95x–2.23x`; naive monotonic online `OR` is **KILLED** at `99.94%` kept keys, then rescued via T3 non-local sliding-window `OR`-mipmap to `26.6%–51.5%` online block skipping at `1.09%–2.99%` missed mass).
> 3. **MODIFY** **Level 3 `WBR-8` Real-Model Weight Raster** (**3a `WBR-8` coding: PROMOTE**, `40.31%` saving vs dense at `p=10%`, `30/30` vs Astra `Null-R`, `77.73%` true temporal clustering; **3b directed `t->t+1` interior MLP handover: KILL**, symmetric persistence `2.68x` survives while directed asymmetry collapses to noise in `L05..L27`, surviving ONLY in lexical bigram layer `L00`; **3c zero-float prefetcher: MODIFY**, beats static magnitude `+15.87 pp`, running freq `+6.55 pp`, and 1-step persistence `+1.30 pp`, reaching `61.7%` of SwiGLU Oracle energy ceiling, yet `74.2%` tile miss rate + SwiGLU's dense tail blocks exact-semantics dense skipping).
> 4. **MODIFY** **Level 4(iii) `[AND-Core, OR-Hull]` Boolean Lattice** (kills persistent 8-tick `AND`-core at `0.092%`; promotes zero-float `POPCNT` modular domain slicing: `62.24%` recall of FP32 `LPI-333b` `S(Code \ Prose)` and `2.34x` held-out `Code-2 / Prose` specificity).
> 5. **MODIFY (Narrow Low-Pass Only) / KILL (Token-Rate LLM Links)** **Level 1 1-Bit Sigma-Delta / Lindley Pulse-Carry** (`4.10x` NRZ / `12.47x` clock-inclusive switching cut vs 4-bit Gray PCM and `44.2x` better charge conservation than lossy clipping, yet **`253.8x` worse instantaneous MSE** than 4-bit PCM at `OSR=1` and blocked by Nyquist `OSR = 5.95x–37.76x` slew-rate wall).
> 6. **KILL (Software `SMBR-8` Void-Masking on `G6` Decode) / MODIFY (Hardware Green Contexts / L2-Only Helpers)** **Level 2 Hopper `H200` SM-Void Hole-Filling** (Opus 5.6's `G6` `split_K` `11/13` ALREADY shrinks layer SM voids to **`0.3953%` (`12/3,036` SM-waves)**, native work-conserving CUDA multi-stream strictly dominates software `SMBR-8` across every sidecar, HBM3e contention stretches primary critical path on HBM-heavy sidecars, and `sm_90` SMEM/register ceilings block intra-SM co-residency in `2/4` realistic TMA/high-reg configs).

---

## 0. Master Verdict Table & Law-4 Evidence Boundary

| Level / Object | Verdict | Primary Metric (Real Data / Exact Model) | Tightened Null / Baseline Result | Law-4 Evidence Tag |
|---|---|---|---|---|
| **Level 3a** · `WBR-8` Emptiness Coding (`28L, 1960` tiles) | **PROMOTE** | `p=10%`: `q=52.82% > 12.51%`, **`40.31%`** saved vs dense (`5.97 b/ev`) | Wins `30/30` vs Astra `Null-R` (`12.91%`), `77.73%` true temporal clustering (`Null-Tok`) | `[EXACT]` + `[MEASURED-CPU: Qwen2.5-1.5B]` |
| **Level 3b** · `POPCNT` Co-Act & `t->t+1` Directed Handover | **KILL** *(directed interior)* / **MODIFY** *(L00 & persistence)* | Co-act mean $\rho = 0.418$ (`L27 = 0.698`); `L05..L27` directed asym `0–2` pairs vs `1.7–2.1` null | Self-persistence `1.18x–2.68x` (`100/100`), ONLY `L00` beats time-reversed null (`18` vs `2.42`, `100/100`) | `[MEASURED-CPU: Qwen2.5-1.5B]` + `[KILLED]` |
| **Level 3c** · Zero-Float `WBR-8` Prefetcher (`B=7, 10%`) | **MODIFY** *(hybrid FP16/W4 prefetch, not exact skip)* | Recall **`25.83%`** (`26.02%` energy = `61.7%` of Oracle `42.17%`), `74.17%` waste | Beats static mag **`+15.87 pp`**, freq **`+6.55 pp`**, 1-step persist **`+1.30 pp`**; handover adds only `+0.56 pp` | `[MEASURED-CPU: Qwen2.5-1.5B]` + `[OPEN-GATE: H200 wall]` |
| **Level 2** · Hopper `H200` `SMBR-8` Void Hole-Filling | **KILL** *(software mask)* / **MODIFY** *(Green Ctx / 4-CTA L2)* | `G6 (11/13)` voids = **`0.395%`** (`0,4,4,4` SMs) vs `pow2_8` `14.44%` | Loses to work-conserving CUDA multi-stream on `3/3` sidecars (`-0.17%`); HBM drafter stretches primary `+0.094` waves | `[EXACT]` + `[MODELLED: H200 sm_90]` + `[KILLED]` |
| **Level 1** · 1-Bit $\Sigma\Delta$ / Lindley Pulse-Carry | **KILL** *(token-rate LLM bus)* / **MODIFY** *(low-pass / rate accum)* | `OSR=1`: **`4.10x`** NRZ (`12.47x` w/ clk) fewer toggles vs 4-bit Gray; `44.2x` better charge vs clip | Instantaneous MSE **`253.8x`** worse than 4-bit PCM (`24.8x` at `OSR=4`); Nyquist wall `OSR=5.95x–37.76x` | `[MEASURED-CPU: Qwen2.5-1.5B]` + `[EXACT]` + `[OPEN-GATE: silicon SPICE]` |
| **Level 4(i)** · Dyadic `OR`-Mipmap (`1->8->64->512`) | **PROMOTE** *(exact-bound)* / **MODIFY** *(T3 non-local online)* | `tau=0.01`: **`0`** false skips, **`6.39x`** Q-head / **`3.90x`** GQA-KV `uint8` speedup | Beats Astra `Null-R` `30/30` (`1.95x–2.23x` lift); monotonic online **KILLED** (`99.94%` kept), T3 non-local skips `26.6%–51.5%` | `[EXACT]` + `[MEASURED-CPU: Qwen2.5-1.5B]` |
| **Level 4(ii)** · Windowed `XOR` Piano Roll + `TWCR-v1` | **PROMOTE** | 8-tok `XOR` exact AUC **`0.9977`**, $\pm 3$ AUC **`0.9574`**, `3/3` top-5 hits; `TWCR-v1` **`146.63 B/tok`** (`53.47x` < FP32, `0` bit err) | Crushes FP32 norm (`0.511`), 1-tok `XOR` (`0.477`), FP32 cos (`0.525`), FP32 8-tok cos (`0.847`); 1-tok `XOR` wire inflates `1.053x` (fixed!) | `[EXACT]` + `[MEASURED-CPU: Qwen2.5-1.5B]` |
| **Level 4(iii)** · `[AND-Core, OR-Hull]` Lattice & 1-Bit Slice | **MODIFY** | `AND`-core `0.092%` (**killed**); 1-bit `POPCNT` diff recovers **`62.24%`** of FP32 `LPI-333b` slice | Held-out `Code-2 / Prose` specificity **`2.34x`** (`14.09%` vs `6.01%`), `Math` shares `11.78%` symbolic overlap | `[MEASURED-CPU: Qwen2.5-1.5B]` |

**Evidence Boundary (`Law 4`):** All neural activations, attention matrices, NLLs, bit-rasters, and round-trip wire tests are measured directly on local CPU from cached `Qwen2.5-1.5B` (`model.safetensors`, `3,087,467,144` B, header SHA-256 `eac4d016...`, blob `8bff19ad...`) running `T = 512` real multi-domain tokens (`Code-1` PPL `7.666`, `Prose` `50.797`, `Math` `8.761`, `Code-2` `4.045`, overall PPL `10.860`). Hopper `H200` co-scheduling (`Level 2`) and CMOS/AER switching bounds (`Level 1`) are exact discrete-event / analytic hardware models; actual `H200` microsecond wall-clock timings, `Qwen3-4B` C4/HumanEval perplexity under sparse prefetching, and SPICE transistor switching energy remain `[OPEN-GATE]` (not fabricated here).

---

## 1. Level 3 (`KG-335E-WEIGHT`): Real `Qwen2.5-1.5B` Binary Weight-Occurrence Raster (`WBR-8`)

**Substrate `[MEASURED-CPU: Qwen2.5-1.5B]`:** All `L = 28` MLP layers (`d = 1536`, `d_ff = 8960`), partitioned at `g = 128` (`70` tiles/layer, `C = 1,960` tiles total, matching `W4A16_g128`) plus a `g = 64` (`140` tiles/layer) ablation on `L14`. Exact tile contribution score $e_{t,l,c} = \sqrt{\sum_{j \in \text{tile}} (h_{t,l,j} \|W_{\mathrm{down}}^{(l)}[:, j]\|_2)^2}$ (matching `LPI-333b`). Token-0 sink diagnostic: calibrating thresholds on `t = 1..511` gives `t=0` firing rate `9.08%` vs `10.00%` (`0.908x`) — no token-0 inflation artifact once excluded from calibration.

### 1.1 Part 3(a): Exact `WBR-8` Emptiness Coding vs Astra's Tightened Nulls & Temporal Decomposition
Using exact `Fraction` accounting (`R = 64` 8-tick rows, raw `1,003,520` bits across all 28 layers), every regime strictly satisfies Astra's exact crossover theorem (`enc < raw` $\iff q > (a + 1/C)/8 = \frac{1961}{15680} = 12.5064\%$ when `a = 1.0`):

| Regime (`T=512, g=128` except noted) | Density $p$ | Empty Byte $q$ | `WBR-8` Bits (`b/ev`) | Save vs Dense | vs Uniform `Null-U` | vs Astra `Null-R` | vs `Null-Tok` (Temporal Only) | Temporal Share of `Null-R` Gain |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `thr_p05` (`28L, C=1960`) | `5.00%` | `72.24%` | `404,128` (`8.05`) | **`59.73%`** | `12.83%` (`30/30`) | **`12.22%`** (`30/30`) | **`9.48%`** (`30/30`) | **`75.16%`** |
| `thr_p10` (`28L, C=1960`) | `10.00%` | `52.82%` | `599,008` (`5.97`) | **`40.31%`** | `14.07%` (`30/30`) | **`12.91%`** (`30/30`) | **`10.33%`** (`30/30`) | **`77.73%`** |
| `thr_p20` (`28L, C=1960`) | `19.98%` | `28.92%` | `838,832` (`4.18`) | **`16.41%`** | `12.66%` (`30/30`) | **`11.12%`** (`30/30`) | **`9.27%`** (`30/30`) | **`81.62%`** |
| `topk_k04` (`28L, C=1960`) | `5.71%` | `68.87%` | `437,880` (`7.64`) | **`56.37%`** | `12.82%` (`30/30`) | **`12.85%`** (`30/30`) | **`8.43%`** (`30/30`) | **`62.42%`** |
| `topk_k07` (`28L, C=1960`) | `10.00%` | `52.56%` | `601,544` (`5.99`) | **`40.06%`** | `13.68%` (`30/30`) | **`13.68%`** (`30/30`) | **`8.68%`** (`30/30`) | **`59.95%`** |
| `topk_k14` (`28L, C=1960`) | `20.00%` | `28.02%` | `847,848` (`4.22`) | **`15.51%`** | `11.73%` (`30/30`) | **`11.75%`** (`30/30`) | **`6.93%`** (`30/30`) | **`55.94%`** |
| `L14 g=128` (`100` seeds, `thr_p10`) | `9.98%` | `53.28%` | `21,288` (`5.95`) | **`40.60%`** | `14.56%` (`100/100`) | **`8.83%`** (`100/100`) | **`12.47%`** (`100/100`) | `147.06%`* |
| `L14 g=64` (`100` seeds, `thr_p10`) | `9.98%` | `52.95%` | `42,752` (`5.98`) | **`40.36%`** | `14.09%` (`100/100`) | **`10.19%`** (`100/100`) | **`11.12%`** (`100/100`) | `110.27%`* |

- **SOP-27 T1/T2 Peel (Decomposition Discovery):** Decomposing `(Null-R - Real) = (Null-R - Null-Tok) [Spatial Skew] + (Null-Tok - Real) [True Temporal Clustering]` proves `WBR-8`'s empty-byte compression on real `Qwen2.5-1.5B` is **NOT** merely static hub-tile popularity: **`55.9%–81.6%`** of the gain over Astra's row-preserving null across all 28 layers is **genuine temporal burst persistence**! *Why does `L14` alone show `>100%` (`Null-Tok > Null-R`)?* Under `thr_p10` on a single layer, quiet vs bursty 8-tick rows have large row-sum variance; `Null-R` pins each quiet row's low count, whereas `Null-Tok` permutes hot tokens evenly across rows, raising nonzero bytes — demonstrating **both** row-level burstiness and per-tile temporal persistence! Tile granularity `g=128` vs `g=64` is invariant (`40.60%` vs `40.36%`). **Sub-verdict 3a: `PROMOTE`.**

### 1.2 Part 3(b): Bitwise Co-Activation `POPCNT(W_a & W_b)` & Causal Handover `W_a & (W_b >> 1)` — Honest Kill of Interior Directed Relay!
Packing `t = 1..511` (`511` bits/tile) into exact Python bit-integers (`int.bit_count()`):

| Layer (`2,415` tile pairs) | Co-Act `POPCNT` Dice vs FP32 $\rho_s$ | Co-Act Top-50 Recall | Self-Persist `a@t->a@t+1` Lift vs `Null-Tok` | Off-Diag Sym Lift vs `Null-Tok` | Directed Asym Pairs ($p<0.01$) Real vs `Null-Tok` | Max Asym $Z$ (Real vs Null p95) |
|---|---:|---:|---:|---:|---:|---:|
| **`L00`** *(lexical input)* | `0.3983` | `20%` | `1.182x` (`100/100`) | `1.069x` (`99/100`) | **`18`** vs `2.42` (**`100/100`**) | **`3.772`** vs `3.317` |
| `L05` | `0.2909` | `14%` | `1.875x` (`100/100`) | `1.294x` (`100/100`) | `2` vs `1.65` (`53/100`) | `3.130` vs `3.317` |
| `L11` | `0.3371` | `20%` | **`2.682x`** (`100/100`) | `1.142x` (`100/100`) | **`0`** vs `1.90` (`0/100`) | `2.646` vs `3.357` |
| `L17` | `0.3867` | `14%` | `2.101x` (`100/100`) | `1.158x` (`100/100`) | `2` vs `1.90` (`42/100`) | `2.887` vs `3.272` |
| `L22` | `0.3952` | `24%` | `2.047x` (`100/100`) | `1.092x` (`100/100`) | `2` vs `2.11` (`40/100`) | `3.400` vs `3.317` |
| **`L27`** *(vocab readout)* | **`0.6976`** *(raw `-0.218`!)* | `28%` | `1.152x` (`100/100`) | `1.028x` (`90/100`) | `1` vs `0.12` (`90/100`) | `2.828` vs `2.828` |

- **Cross-Layer Handover (`L14 -> L15`, `4,900` directed pairs):** Intra-token same-$t$ coupling (`39,750`) exceeds cross-time `t->t+1` forward (`33,515`) and reverse (`35,179`), with only **`1 / 4,900` (`0.02%`)** significant asymmetric pairs (pure null noise).
- **SOP-25/27 `T1–T4` Peel (Why Interior Directed Handover Fails):**
  - **T1 (Normalization Trap):** Raw `POPCNT(W_a & W_b)` is anti-correlated with FP32 correlation on `L27` (`-0.218`) because hub-tile marginals dominate intersections; Dice normalization (`2|A&B|/(|A|+|B|)`) rescues `L27` to `+0.698`, yet interior `L00..L22` remain `0.291–0.398` (mean `0.418 < 0.60` kill gate) because hard `10%` binarization discards sub-threshold continuous covariance.
  - **T2/T4 (Stateless MLP Bedrock):** Self-persistence (`2.68x` at `L11`, `100/100` wins) and symmetric off-diagonal topic co-persistence (`1.07x–1.29x`) are genuinely real — **yet directed `A@t -> B@t+1` handover asymmetry vs time-reversed `W_a & (W_b << 1)` is indistinguishable from noise in `L05..L27`!** Mechanistically, Transformer MLPs have **zero recurrent `t -> t+1` weight-to-weight wires**; temporal state passes exclusively through the **attention KV cache**. Only `L00` (`18` asymmetric pairs vs `2.42` null, `100/100` wins) shows real directed `t -> t+1` handover because `L00` directly reads raw BPE token bigrams (`def` -> space -> ident, `:` -> `\n`). **Sub-verdict 3b: `KILL` interior directed handover / `MODIFY` to symmetric persistence + `L00` bigram & intra-token depth graphs.**

### 1.3 Part 3(c): Strictly Causal Zero-Float Binary-Raster Weight Prefetcher (All `28` Layers, `t = 128..510`)
Evaluated strictly causally on `383` held-out tokens (`Prose`, `Math`, `Code-2`, warmed up on `Code-1` `t=1..127`), using **zero floating-point operations** (`1`-byte `WBR-8` shift register + integer handover table, `70 B/layer/step` metadata vs `21.29 MB/layer` dense `W4A16_g128`):

| Predictor (`B = 7/70 = 10%` tiles/layer) | All-Eval Recall | `Prose` Recall | `Math` Recall | `Code-2` Recall | Waste (`1-P`) | Energy Captured (`%` of Oracle) | Exact-TopB HBM Saved vs Dense |
|---|---:|---:|---:|---:|---:|---:|---:|
| `static_magnitude` (`LPI-333b` static) | `9.96%` | `9.95%` | `9.87%` | `10.05%` | `90.04%` | `8.56%` (`20.3%`) | `81.00%` |
| `causal_running_freq` | `19.28%` | `16.53%` | `20.67%` | `20.64%` | `80.72%` | `23.51%` (`55.7%`) | `81.93%` |
| `wbr8_handover_only` (`W_a & (W_b>>1)`) | `21.17%` | `17.80%` | `22.92%` | `22.78%` | `78.83%` | `24.20%` (`57.4%`) | `82.12%` |
| `naive_1step_persistence` (`mask(t)`) | `24.53%` | `23.60%` | `26.48%` | `23.50%` | `75.47%` | `23.73%` (`56.3%`) | `82.45%` |
| `wbr8_recency_only` (`1`-byte shift reg) | `25.27%` | `23.84%` | `26.79%` | `25.18%` | `74.73%` | `25.69%` (`60.9%`) | `82.53%` |
| **`wbr8_full_zero_float`** *(recency + HO)* | **`25.83%`** | **`23.98%`** | **`27.48%`** | **`26.02%`** | **`74.17%`** | **`26.02%` (`61.7%`)** | **`82.58%`** |
| `oracle_top_b_ceiling` *(clairvoyant)* | `100.00%` | `100.00%` | `100.00%` | `100.00%` | `0.00%` | **`42.17%` (`100%`)** | `90.00%` |

*(At `B = 14/70 = 20%`: `static_mag` `20.03%`, `freq` `31.14%`, `persist` `34.34%`, `wbr8_full` `35.37%` [`39.49%` energy = `69.6%` of Oracle `56.72%`], while **`wbr8_recency_only` `35.59%` edges out `wbr8_full` by `+0.22 pp`** because stale `Code-1` handover slightly poisons `Prose` [`32.49%` vs `34.34%`] right after the domain switch!)*

- **SOP-27 T1–T4 Verdict on Level 3 (`MODIFY`):**
  1. **Real Win:** At `B=7`, zero-float `WBR-8` beats `static_magnitude` by **`+15.87 pp`** (`2.59x` recall, `3.04x` energy), `causal_running_freq` by **`+6.55 pp`**, and `naive_1step_persistence` by **`+1.30 pp`** (winning all 3 domains, `+2.52 pp` on `Code-2`).
  2. **Honest Attribution:** Almost ALL of the lift over persistence (`+0.74 pp` of `+1.30 pp` at `B=7`, and `100%` at `B=14`!) comes from the **1-byte temporal recency shift register (`wbr8_recency_only`)**, NOT from directed handover (`+0.56 pp` at `B=7`, `-0.22 pp` at `B=14`) — 100% consistent with our Part 3(b) kill of interior directed handovers!
  3. **Hard `T4` SwiGLU Wall:** Even the **100% Oracle** top-`10%` tiles capture only `42.17%` of squared tile energy (`56.72%` at top-`20%`), because SwiGLU is dense heavy-tailed (not hard-zero ReLU). Therefore, **do NOT use `WBR-8` to drop dense MLP tiles**; **MODIFY** it into a **zero-float `1`-byte recency prefetcher for hybrid precision upgrades** (`LPI-333b` `Q2_bulk + 10% FP16_prefetch` or CPU-offloaded expert/tile staging), dropping the stale `70 x 70` handover matrix!

---

## 2. Level 2 (`KG-335E-GPU`): Hopper `H200` (`P = 132` SMs) Binary Void Raster — **KILL Software `SMBR-8` Masking**

**Exact Model `[EXACT]` + `[MODELLED: H200 sm_90]`:** `Qwen3-4B` (`qkv: 2560x6144 [w=48]`, `o: 4096x2560 [w=20]`, `gate_up: 2560x19456 [w=152]`, `down: 9728x2560 [w=20]`, `BN = 128`, `L = 36`) on Hopper `H200` (`P = 132` SMs, `65,536` regs/SM, `228 KB` SMEM/SM, `3,400 GB/s` realistic HBM3e):

| Split Policy (1 Layer = 4 Projs) | `split_K` (`qkv/o/gu/dn`) | Total CTAs | Waves | Tail Void SMs (`qkv/o/gu/dn`) | Layer Void Fraction | SM Utilization |
|---|---|---:|---:|---|---:|---:|
| **`g6_farey_11_13`** *(deployed)* | `11 / 13 / 13 / 13` | `3,024` | `23` | **`0 / 4 / 4 / 4`** (`12` total) | **`0.3953%`** | **`99.6047%`** |
| `pow2_32` | `32 / 32 / 32 / 32` | `7,680` | `59` | `48 / 20 / 20 / 20` (`108`) | `1.3867%` | `98.6133%` |
| `pow2_8` | `8 / 8 / 8 / 8` | `1,920` | `17` | `12 / 104 / 104 / 104` (`324`) | `14.4385%` | `85.5615%` |
| `unsplit_1` | `1 / 1 / 1 / 1` | `240` | `5` | `84 / 112 / 112 / 112` (`420`) | `63.6364%` | `36.3636%` |

### Co-Scheduling Against Astra's Strict Work-Conserving CUDA Multi-Stream Baseline (Waves / Layer)

| Split Policy & Sidecar (`CTAs`, HBM pressure) | Serial | CUDA Work-Conserving | `SMBR-8` Explicit | `TBR-8` Barrier | CTAs Packed | Primary Stretch | `SMBR-8` vs CUDA Stream |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`G6` + `tiny_4cta_meta` (`4`, `0.05x`)** | `24.000` | **`23.002`** (`+4.16%`) | `23.042` | `23.042` | `4 / 4` | `+0.002` | **`-0.174%` (LOSES)** |
| **`G6` + `AstraRank4Head` (`84`, `0.05x`)** | `24.000` | `24.005` (`-0.02%`) | `24.045` | `24.043` | `12 / 84` | `+0.005` | **`-0.167%` (LOSES)** |
| **`G6` + `W4 drafter` (`120`, `1.00x` HBM)** | `24.000` | `24.094` (**`-0.39%`**) | `24.134` | `24.102` | `12 / 120` | **`+0.094`** | **`-0.166%` (LOSES)** |
| `pow2_8` + `AstraRank4Head` (`84`, `0.05x`) | `18.000` | **`17.005`** (`+5.53%`) | `17.045` | `17.040` | `84 / 84` | `+0.005` | **`-0.235%` (LOSES)** |
| `pow2_8` + `W4 drafter` (`120`, `1.00x` HBM) | `18.000` | `17.475` (`+2.92%`) | `17.515` | `17.415` | `120 / 120` | **`+0.475`** | **`-0.229%` (LOSES)** |

- **Four Exact Hardware `T4` Obstructions (SOP-27 Peel):**
  1. **`G6` Cannibalization (`[EXACT]`):** Opus 5.6's Diophantine `split_K` (`11/13`) ALREADY harvested `99.60%` of SM wave slots (`0` voids in `qkv`, only `4` SMs in `o/gate_up/down`). Packing `AstraRank4Head` (`84` CTAs) or `W4` drafter (`120` CTAs) into `12` scattered void SMs STILL leaves `72–108` spillover CTAs requiring a full extra wave — zero wave reduction!
  2. **Hardware Work-Conserving Equivalence:** On idle tail SMs, Hopper's native GigaThread block scheduler with standard CUDA Multi-Stream achieves the **exact same void-packing** as explicit software `SMBR-8` bitmasks with **zero** software mask-construction/barrier tax (`SMBR-8` loses `-0.17%` to `-0.80%` on every tested case!).
  3. **HBM3e Bandwidth Roofline Contention:** At `B = 1` decode, `~96` active `W4A16_g128` SMs already saturate H200's `3,400 GB/s` HBM3e bus. Co-scheduling an HBM-reading sidecar (`W4` drafter / `LPI-333b` async weight fetch) splits HBM bandwidth and stretches the primary critical path (`+0.094` waves under `G6`, `+0.475` under `pow2_8`).
  4. **Intra-SM Register & SMEM Collision (`sm_90`):** Attempting warp-level hole-filling *inside* memory-stalled active SMs hits hard silicon walls:
     - `tma_doublebuf_primary` (`160 KB` SMEM + `80 KB` sidecar > `228 KB`): **`0` co-resident CTAs (`SMEM_overflow`)**;
     - `high_reg_2cta_primary` (`2 x 256 thr x 128 regs = 65,536` regs -> `0` regs left + `36 KB < 48 KB` SMEM): **`0` co-resident CTAs (`REG_and_SMEM_overflow`)**;
     - Only `light_primary_1cta` (`64 KB` SMEM) and `warpgroup_wgmma_primary` (`180 KB` + `48 KB` = exact `228 KB`) admit `1` lightweight sidecar CTA.
- **Verdict (`KILL` software `SMBR-8` void-masking / `MODIFY`):** Drop software `SMBR-8` void-packing completely on `G6` decode; use native CUDA Multi-Stream (or Hopper **Green Contexts** strictly when deterministic QoS SM-isolation is needed for latency-critical L2/compute-only `<=4`-CTA helpers like `AstraRank4Head` FP32 contractions or metadata kernels during `split_K` reduction stalls).

---

## 3. Level 1 (`KG-335E-PULSE`): 1-Bit Sigma-Delta / Lindley Pulse-Carry on Real `Qwen2.5-1.5B` Streams

**Real Signal Substrate `[MEASURED-CPU: Qwen2.5-1.5B]`:** `180` real bursty activation streams (`60` MLP neurons, `60` MLP tile energies, `60` residual channels across `L0, L7, L14, L21, L27`, `t = 1..511`, normalized to `[0, 1]`), verifying exact Lindley charge conservation $\sum b_k + u_N = \sum x_k$ (`< 1e-6` error across every stream).

| Signaling Scheme (`60` Real MLP Neuron Streams, $p = 12.35\%$) | NRZ Toggles / Tok (`CV^2` proxy) | Toggles w/ Sync Clock | Instantaneous MSE (Ratio vs 4b PCM) | `LP-8` Window MSE | Rel. Cumulative Charge Error |
|---|---:|---:|---:|---:|---:|
| Sync `4-bit` Gray PCM | `0.980` | `2.980` | `0.000327` (`1.0x`) | `0.000054` | `~0.001` |
| Sync `8-bit` Gray PCM | `2.777` | `4.777` | `0.000001` (`0.003x`) | `< 1e-6` | `< 1e-4` |
| Lossy `1-bit` Threshold Clip ($\theta=0.5$, zero carry) | `0.063` | `0.063` | `0.028320` (`86.6x`) | `0.012948` | **`69.97%`** *(catastrophic!)* |
| **1-Bit $\Sigma\Delta$ / Lindley (`OSR = 1`)** | **`0.239`** (**`4.10x` cut**) | **`0.239`** (**`12.47x` cut**) | **`0.082986` (`253.8x` WORSE!)** | **`0.002424`** (`5.34x` < clip) | **`1.58%`** (**`44.2x` < clip**) |
| 1-Bit $\Sigma\Delta$ / Lindley (`OSR = 2`) | `0.463` (`2.11x`) | `0.463` | `0.027819` (`85.1x`) | `0.000635` | `0.81%` |
| 1-Bit $\Sigma\Delta$ / Lindley (`OSR = 4`) | `0.913` (`1.07x` — *erased!*) | `0.913` | `0.008107` (**`24.8x` WORSE**) | `0.000168` | `0.42%` |
| 1-Bit $\Sigma\Delta$ / Lindley (`OSR = 8`) | `1.813` *(1.85x MORE!)* | `1.813` | `0.002237` (`6.84x` worse) | `0.000041` | `0.19%` |

*(Real `Qwen2.5-1.5B` tile energies [$p=22.34\%$] and residual channels [$p=21.94\%$] show the identical law: `OSR=1` cuts Gray+clk toggles `6.5x–8.4x` and cuts charge error `159x–164x` vs clipping, yet instantaneous MSE is `380x–435x` worse than 4-bit PCM!)*

- **Exact Hardware `T4` Obstructions (SOP-27 Peel):**
  1. **Non-Bandlimited Discontinuity & Nyquist Slew-Rate Wall (`[EXACT]`):** 1st-order $\Sigma\Delta$ shapes quantization noise into high frequencies ($O(1/W^2)$ low-pass suppression), which works ONLY for **oversampled bandlimited signals**. Token-to-token LLM activations jump discontinuously at every token (`OSR = 1`), so carrying residual charge to the *next* token injects `253.8x` higher single-token MSE than 4-bit PCM! Matching 4-bit / 6-bit / 8-bit PCM SQNR (`25.8 / 37.9 / 49.9 dB`) requires **`OSR = 5.95x / 14.99x / 37.76x`** (`11.9 / 30.0 / 75.5 GHz` pulse rates on a 2 GHz wire — physically blocked by CMOS RC wire slew-rate, jitter, and erasing all switching savings by `OSR = 4`!).
  2. **Multiplexed AER Handshaking Crossover (`[EXACT]`):** For a shared bus of $C$ channels, asynchronous Address-Event Representation costs $\frac{1}{2}\lceil \log_2 C \rceil + h_{\mathrm{hs}}$ edges/event vs $\frac{B}{2} + c_{\mathrm{clk}}$ synchronous edges/slot, yielding exact crossover $p^*_{\mathrm{AER}} = (0.5B + c_{\mathrm{clk}}) / (0.5\lceil\log_2 C\rceil + h_{\mathrm{hs}})$. For `C = 8,960` MLP neurons (`14`-bit addr) with 4-phase handshaking (`h_hs = 4`) vs 4-bit sync bus, **`p*_AER = 20.45%`**: real MLP neurons (`12.35%`) pass, while real tile energy buses (`22.34%`) **FAIL** (`22.34% > 20.45%`)!
- **Verdict:** **KILL** 1-bit $\Sigma\Delta$/Lindley pulse-carry for instantaneous token-rate LLM activation buses; **MODIFY** strictly for **low-pass / rate-integrated neuromorphic accumulators, energy/activity telemetry counters, and multi-token moving-average gradient/sparsity monitors** where exact charge conservation (`44.2x–164x` < clip) and `4.1x–12.5x` dynamic switching reduction genuinely hold without needing instantaneous per-token precision.

---

## 4. Level 4 (`KG-335E-CREATIVE`): Three Executable Out-of-the-Box Binary-Time Inventions

### 4.1 Invention 4(i): Dyadic Temporal `OR`-Mipmap (`1 -> 8 -> 64 -> 512` Octree in Time) on Real `Qwen2.5-1.5B` Attention
4-level `uint8` `OR`-pyramid (`L0: 512, L1: 64, L2: 8, L3: 1`, exact metadata overhead `+14.258%` = `73/512` bits) tested on ALL `336` query heads AND `56` GQA KV-heads (`6` Q-heads OR'd per KV-head) of real `Qwen2.5-1.5B` at `t = 511`:

| Threshold $\tau$ & Head Granularity | Active Density | Exact False Skips | `L1 (8-tok)` Skip | `L2 (64-tok)` Skip (vs Astra `Null-R`) | `uint8` Op Speedup (Bit-Op Speedup) | Clustering Lift vs `Null-R` (`30/30` wins) |
|---|---:|---:|---:|---:|---:|---:|
| `tau=0.001` · `336` Q-Heads | `10.63%` | **`0`** | `75.27%` | `47.32%` (`6.62%`) | **`2.90x`** (`3.02x`) | **`1.99x`** (`30/30`) |
| `tau=0.001` · `56` GQA KV-Heads | `24.22%` | **`0`** | `49.25%` | `16.30%` (`0.01%`) | **`1.55x`** (`1.59x`) | **`1.55x`** (`30/30`) |
| **`tau=0.01` · `336` Q-Heads** | `2.37%` | **`0`** | **`91.10%`** | **`71.02%`** (`28.41%`) | **`6.39x`** (`7.00x`) | **`1.95x`** (`30/30`) |
| **`tau=0.01` · `56` GQA KV-Heads** | `6.43%` | **`0`** | **`82.45%`** | **`60.27%`** (`3.59%`) | **`3.90x`** (`4.12x`) | **`2.23x`** (`30/30`) |
| `tau=0.05` · `336` Q-Heads | `0.58%` | **`0`** | `96.57%` | `78.53%` (`68.50%`) | **`10.83x`** (`12.72x`) | **`1.30x`** (`30/30`) |
| `tau=0.05` · `56` GQA KV-Heads | `1.64%` | **`0`** | `92.38%` | `71.88%` (`35.48%`) | **`7.01x`** (`7.76x`) | **`1.72x`** (`30/30`) |

- **SOP-25/27 Online Causal Kill & T3 Rescue (`[MEASURED-CPU: Qwen2.5-1.5B]`):**
  - **T1/T2 Catch (Monotonic Historical `OR`-Mipmap KILLED!):** When building an online causal `OR`-mipmap monotonically from past query hits (`OR_{t'<t} hit(t',k)`), every token $k$ is hit locally by $t' = k+1$ right after creation and stays `1` forever! Result at $\tau = 0.01$: monotonic historical `OR` keeps **`99.94%` of GQA KV keys (`99.82%` of 8-tok Q-blocks)** — `0%` practical skipping!
  - **T3 Inversion (Non-Local Sliding-Window `OR`-Mipmap RESCUED!):** Tracking ONLY non-local hits (`dist > 8`) over a 32-step sliding window quantized to `8`-token `L1` blocks + always pinning sink `[0..7]` and local `[t-7..t]` slashes kept KV blocks at $\tau = 0.01$ to **`48.52%` (`51.48%` skipped!)** per Q-head (`2.99%` missed mass) and **`73.43%` (`26.57%` skipped!)** per GQA KV-head (`1.09%` missed mass); at $\tau = 0.05$, **`73.71%` Q-head / `54.42%` GQA-KV skipped** (`10.39%` / `5.07%` missed mass).
  - **Verdict:** **PROMOTE** exact-bound `OR`-Mipmap (e.g., Quest/min-max key bounding-box certified skipping -> `0` exact false skips, `3.9x–10.8x` speedup); **KILL** monotonic historical `OR` and **MODIFY** online causal KV indexing to the T3 non-local sliding-window `OR`-mipmap (next gate: long-context `8K–32K` PPL check).

### 4.2 Invention 4(ii): Differential `XOR` Weight-Cloud Piano Roll (`transverse-interp` Bridge) — **PROMOTE!**
Blind domain-boundary detection across `t = 128` (`Code-1 -> Prose`), `t = 256` (`Prose -> Math`), `t = 384` (`Math -> Code-2`) on `T = 512` real `Qwen2.5-1.5B` activations:

| Boundary Detector (Evaluated on `t = 16..495`) | Exact Boundary Z-Scores `[128, 256, 384]` | Mean Exact $Z$ | Exact ROC-AUC | $\pm 3$-Tok Window AUC | Top-3 / Top-5 NMS Hits (of 3) |
|---|---:|---:|---:|---:|---:|
| `fp32_raw_resid_norm_jump` *(FP32 baseline)* | `[+0.78, -0.79, -0.07]` | `-0.026` | `0.5318` | `0.5110` | `0/3` / `0/3` |
| `fp32_resid_l2_delta` *(FP32 baseline)* | `[+1.03, +0.98, +0.89]` | `+0.966` | `0.8705` | `0.4690` | `0/3` / `0/3` |
| `bin_xor_1tok_all28L` *(raw 1-tok XOR)* | `[+0.05, +0.91, +0.26]` | `+0.404` | `0.6709` | `0.4768` | `0/3` / `0/3` |
| `bin_xor_1tok_late_L21_27` *(late 1-tok XOR)* | `[-0.86, -0.78, -0.70]` | `-0.779` | `0.1701` | `0.3225` | `0/3` / `0/3` |
| `fp32_resid_cosine_jump` *(strong FP32)* | `[+2.13, +1.74, +2.41]` | `+2.095` | `0.9839` | `0.5246` | `1/3` / `2/3` |
| `fp32_win8_tile_cosine_jump` *(FP32 8-tok win)* | `[+2.48, +1.83, +3.15]` | `+2.483` | `0.9701` | `0.8466` | `1/3` / `1/3` |
| `bin_xor_win8_late_L14_27` *(1-bit late 8-tok)* | `[+2.73, +2.38, +2.36]` | `+2.493` | `0.9885` | `0.9215` | `1/3` / `2/3` |
| **`bin_xor_win8_all28L` (Zero-Float `WBR-8` `XOR`)** | **`[+3.96, +2.16, +2.57]`** | **`+2.898`** | **`0.9977`** | **`0.9574`** | **`2/3` / `3/3`** *(`128, 385, 252`)* |

- **SOP-27 T1 Discovery (Why Windowed `OR`-Signature `XOR` Beats Even Full FP32 8-Token Cosine!):** Raw single-token `XOR` (`0.477` window AUC) is drowned by lexical token-to-token switching (and late layers `L21..27` actually *dip* `Z = -0.78` on the exact boundary token before context updates!). Taking the 8-token binary `OR`-envelope $S_t = \bigvee_{u=t}^{t+7} B_u$ first filters single-token lexical jitter, and its pure bitwise `POPCNT(S_t ^ S_{t-8})` achieves **`0.9977` exact AUC / `0.9574` $\pm 3$-window AUC / `3/3` top-5 blind peaks**, beating full `1,960`-float FP32 8-token cosine (`0.8466`) by **`+11.08 pp`** because binary support presence is immune to single-channel magnitude outliers!
- **Exact `uint8` Wire Schema for Raz's `transverse-interp` Weight-Cloud GUI (`TWCR-v1`, Verified `0` Bit Errors):**
  - **16-byte little-endian header:** `struct.pack("<4sBBHHHI", b"TWCR", 1, flags, n_layers=28, n_tiles=70, n_frames=512, payload_bytes)` where `flags.bit0 = use_xor_plane`, `flags.bit1 = wbr8_skip`.
  - **Per 8-tick stripe payload:** `u8 row_flag` + (`u16 stripe_flux` + `ceil(C/8)=245 B` column presence bitmap + nonzero `uint8` bytes).
  - **Crucial SOP-27 Wire Catch (`1.0532x` `XOR` Expansion):** Transmitting raw `WBR-8` bitplanes (`flags.bit0 = 0`) uses **`75,076 B` (`146.63 B/tok` — `53.47x` smaller than `4,014,080 B` FP32!)**, whereas 1-token `XOR` (`flags.bit0 = 1`) uses **`79,073 B` (`154.44 B/tok`, `+5.32%` larger)**! Why? Exact binary-Markov identity: at density $p = 10.00\%$ and self-persistence $P(1|1) = 0.247 < 0.50$, 1-token `XOR` turns isolated `1` pulses into `11` doublets, raising bit density from `9.998%` to $2p(1 - P(1|1)) = 15.06\%$ (measured **`15.057%`**!). **Rule for `transverse-interp` GUI:** Always ship **`TWCR-v1` with `flags.bit0 = 0`** (`146.63 B/tok`, `53.47x` < FP32) and compute windowed `8`-token `XOR` flux client-side in `O(C/64)` `XOR+POPCNT` ops!

### 4.3 Invention 4(iii) (Wildcard): Binary `[AND-Core, OR-Hull]` Interval Lattice & 1-Bit Boolean Domain Slicing (`MODIFY`)
Over every `8`-token window (`64 x 1,960` cells at `p = 10%`), pure Boolean `AND`/`OR`/`XOR` partitions all weight tiles into `Dead Void (00) = 52.816%`, `Dynamic Specialist (01) = 47.092%`, and `Persistent Core (11) = 0.092%` (`100.000%` exact partition) — **honestly killing any hope of a large static `8`-tick `AND`-core**. However, pure zero-float `POPCNT` differential ranking (`pc(Code-1) - pc(Prose)`, top-`196`) recovers **`62.24%`** recall (`Jaccard 0.4519`) of the continuous FP32 `LPI-333b` differential circuit `S(Code-1 \ Prose)` (exceeding FP32's own `Code-1` vs `Code-2` cross-file Jaccard `0.2895`!), and the 1-bit Boolean slice `bm_code1 & ~bm_prose` (`259` tiles) fires at **`14.09%`** on held-out `Code-2` vs **`6.01%`** on `Prose` (**`2.34x`** out-of-sample specificity; `Math` fires at `11.78%` due to shared formal-operator/symbol MLP circuits!).

---

## 5. Exact R4 3-Mode Verification & Artifact Digests

All three isolated R4 verification modes (`-I -B`, `-I -O -B`, `-I -B -W error`) ran on CPU (`torch.set_num_threads(1)`, `torch.use_deterministic_algorithms(True)`, `0` bare `assert`s verified via AST walk) and produced **byte-for-byte identical JSON (`cmp` OK)**:

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi335b_probe
SCRATCH=$(mktemp -d)
"$PY" -I -B probe_kg335e_multiscale_binary.py
"$PY" -I -O -B probe_kg335e_multiscale_binary.py "$SCRATCH/opt.json"
"$PY" -I -B -W error probe_kg335e_multiscale_binary.py "$SCRATCH/warn.json"
cmp KG335E_RESULTS.json "$SCRATCH/opt.json" && cmp KG335E_RESULTS.json "$SCRATCH/warn.json"
sha256sum --check SHA256SUMS
```

- `probe_kg335e_multiscale_binary.py`: `ac690d952efc05c0d28e6a92caab2820e7924a1f2f1ec8ec6cbd7f7497d3c15c`
- `KG335E_RESULTS.json`: `3cb57ce0095d3c4fdc8868dcbd5f5c47e8ca259fcf71a418ad6503f1fea13e3e`
- `TWCR-v1` XOR wire test vector: `1c788f1e51a50b59de68af35b9865d12392bfd0a11b68498c9184ebbc62a56cd`
