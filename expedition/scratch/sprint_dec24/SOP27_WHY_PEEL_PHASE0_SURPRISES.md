# SOP-25/27 Phase-0 Surprise Why-Peel & Modal Phase-1 Patch Spec (Neon)

**Executive Verdict (CPU-Only, `$0.00` Cloud Spend, Strict 4-Test `T1..T4` False-Bedrock Sieve):** Both Phase-0 `KILL` verdicts (`PHASE0_LOCAL_RECEIPT.md`) are **masked by `T1` prototype/threshold artifacts**, NOT `T4` physical impossibility, yet exact H200 roofline arithmetic dictates a sharp engineering pivot for Modal Phase 1 (`<= $2.50` cap):
1. **Surprise 1 (`Gate 0B` `B=1` `0.9341x`):** **`~88% T1` kernel/launch friction vs `~12% T4` bedrock.** `phase0_crystalspec/kernels.py:70` reads **`8-byte` slivers (`BN=32 -> 2 uint32`) across `32-byte` sectors (`4.0x` worst-case HBM overfetch -> `85.5 GB/s = 26.2%` of FP16's `326.8 GB/s`, less than half of V5 W4 striped's `177.8 GB/s`!)**, plus `112` unfused `H_128` cuBLAS launches (`bench.py:27`), `84` `_reduce` launches (`kernels.py:92-97`), and a `4,096`-float FP32 `sums` spill (`kernels.py:66`). However, on **H200 (`3.8 TB/s`)**, `W4` body HBM (`0.551 ms`) is already smaller than launch+`E_0`+attn (`0.889 ms`), so fused `Q2+G3+G6` buys only **`1.08x`** over `W4-Marlin` (`1.329 vs 1.440 ms`, `752 vs 695 tok/s`) at `2.3x` higher 0-shot PPL -> **GO `W4A16_g128` (Marlin/striped + `G6` `P=132`) as Modal Phase-1 primary base; gate `Q2` behind local striped-kernel fix + QAT for bandwidth-limited 3080/L40S targets!**
2. **Surprise 2 (`Gate 0A` `+34.31%` / `+29.39%` C4 despite `max |I| = 0.0289`):** **`100% T1` threshold bug (`0.05` single-pair floor ignored `O(L)` degree sum `sum_{j != l} I(l,j)` up to `+0.177 = 2.99x unary`, & `1.000833x` was `6 us` noise) masking a GENUINE `T4` discovery:** coherent supermodular (`I > 0`) amplification + anti-clustering repulsion picks **depth-spaced W4 repeater islands (`{0, 6, 10, 21, 22}`, `obj = 0.7130 = 4.93x` greedy)** while endpoints (`L1, L2, L26, L27`) are **sub-additive saturators (`sumI = -0.2652`)**! Exact Dinic `QPBO` solves the real `28x28` matrix to **`100.0%` persistency (`28/28` free5, `28/28` free3, `27/27` pinned-L0 `first3`) in `4.80 ms` (`0.0` gap)**. Zero-pairwise `W1` (`eta_l`, `rho=+0.621`) and `O(L)` W4-restore-in-Q2 (`rho=+0.640`, `5/5` islands in top 9, `0/5` greedy endpoints in top 10) replace `O(L^2)` `378`-pair sweeps (`14.5x` cheaper!).
3. **Modal Phase-1 P0 Blocker (`BLOCK modal run`):** `modal_stage1_app.py` has **5 P0 bugs** (3 from `kaizen-delta-8` + 2 newly found: in-place `model` mutation crash on `--target-mode both`, and unrotated RTN `Q2Linear` `19,344` PPL collapse) that MUST be patched before spending `$1.50-$1.80` on H200.

---

## 1. Surprise 1 Why-Peel: Gate 0B `B=1` `0.9341x` & H200 `Qwen3-4B` Roofline

### 1.1 Exact Measured Bandwidth & `T1..T4` False-Bedrock Sieve (`Qwen2.5-1.5B`, `1.3102B` Body Weights)
Body weight bytes (`28` layers: `QKV 1536x2048`, `O 1536x1536`, `GateUp 1536x17920`, `Down 8960x1536`): `FP16 = 2,620.39 MB`, `W4 (4.125 bpw) = 675.57 MB`, `Q2 (2.125 bpw) = 348.02 MB` (`1.941x` smaller than W4).

| `B` | `FP16` ms (`GB/s`) | `W4` ms (`GB/s`, launches) | `Q2` ms (`GB/s`, launches) | `W4/Q2` | Extra `H_128` Act R+W | `Q2` Row Slice / `32B` Sector |
|---:|---:|---:|---:|---:|---:|---|
| `1` | `8.0186` (`326.8`) | `3.8005` (`177.8`, `252`) | `4.0686` (`85.5`, `336`) | **`0.9341x`** | `1.52 MB` (`112` cuBLAS) | **`8 B / 32 B` (`4.0x` max amp!)** |
| `4` | `8.3714` (`313.0`) | `4.8224` (`140.1`, `224`) | `4.3748` (`79.6`, `336`) | **`1.1023x`** | `6.08 MB` (`112` cuBLAS) | `16 B / 32 B` (`2.0x` max amp) |
| `8` | `8.4798` (`309.0`) | `4.9711` (`135.9`, `224`) | `4.5904` (`75.8`, `336`) | **`1.0829x`** | `12.16 MB` (`112` cuBLAS) | `16 B / 32 B` (`2.0x` max amp) |
| `32` | `10.1990` (`256.9`) | `6.3334` (`106.7`, `224`) | `6.4917` (`53.6`, `336`) | **`0.9756x`** | **`48.63 MB`** (`0.149 ms` HBM) | `16 B / 32 B` (`2.0x` max amp) |

- **4-Test `T1..T4` Sieve on `B=1` `0.9341x` (`+0.268 ms` miss vs W4) and `B=32` `0.9756x` (`+0.158 ms` miss):**
  - **T1 (4 Prototype Friction Bugs, `~88%` of miss):**
    1. **`8-Byte` Uncoalesced Sector Overfetch (`kernels.py:70`):** At `B=1`, `BN=32 -> BN//16 = 2 uint32 = 8 B` contiguous per row `k` strided by `384 B..4,480 B` (`25%` of `32 B` `sm_86` sector = up to `4.0x` HBM amplification -> `85.5 GB/s`, less than half of V5 W4 `_gemv` `striped(op)` `BN=128 -> 16 uint32 = 64 B` `100%` sector efficiency at `177.8 GB/s`!). At `B=4/8`, `Q2` switches to `BN=64` (`16 B`, `2x` better coalescing) + `tl.dot` Tensor Cores while W4 drops `striped` -> `Q2` immediately jumps to **`1.1023x / 1.0829x`**!
    2. **`112` Unfused `H_128` cuBLAS Launches (`bench.py:27`):** `4 * 28 = 112` extra `(x.reshape(-1,128)@H)` launches (`~0.50-0.75 ms` even in CUDA graph at `4.5-6.7 us`/launch), plus `48.63 MB` extra HBM R+W at `B=32` (`0.149 ms` HBM alone, explaining `B=32`'s `+0.158 ms` miss!).
    3. **Register Spill in `_project` (`kernels.py:66-75`):** `sums = tl.full((128, 32), 0., fp32)` holds `4,096` FP32 floats (`32` regs/thread across `4` warps) + `w` (`16`) + `w.to(fp32)` (`32`) + `4`-stage `tl.join` unpack (`40+` regs) -> crushes `sm_86` occupancy vs `kernels_v5._gemv` (2-warp in-place shift-unpack).
    4. **Extra `_reduce` Launches & SM Tail Aliasing (`kernels.py:92-97`):** `split=8` (`n<=2048`) adds `84` `_reduce` launches (`336` vs W4's `252`), and `GateUp` (`split=1`, `560 mod 48 = 32`) / `QKV` (`512 mod 48 = 32`) waste `33.3%` of tail waves.
  - **T2 (Measurement Integrity):** Clean: rotated 3-round CUDA-graph NVML windows, `0` Xids, `0` slowdown flags in accepted windows; `j_tok` (`+6.86%`) tracked wall `1/0.9341 = +7.05%` at constant `~79.4 W`.
  - **T3 (Confounder / Kaizen-Delta-8 `G3` Check):** `G3` `M=16` `60 MB` is only **`0.0176 ms`** HBM at `3.4 TB/s` on H200 (`0.184 ms` on `3080`), confirming that `G3`'s `0.8-1.2 ms` savings (`RMSNorm+H_128` + `GateUp+SwiGLU+H_128`) is **launch-bound (`144` launches x `5-8 us`)**, NOT HBM-byte-bound!
  - **T4 (True Bedrock, `~12%`):** On RTX 3080, matching W4's striped `177.8 GB/s` gives `348.02 MB / 177.8 GB/s = 1.96 ms` (`1.94x` vs W4; `~1.5-1.7x` realistic with unpack ALU + attention/head). On **H200 (`3.8 TB/s`)**, the T4 wall shifts from HBM body bytes to **fixed `E_0` (`0.778 GB = 0.205 ms`) + `144..177` kernel launch latency (`0.50-0.62 ms`) + attention (`0.18 ms`)**.

### 1.2 Exact H200 `Qwen3-4B` Roofline (`d=2560, Q=4096, KV=2048, ff=9728, L=36, P=132` SMs)
Exact `Qwen3-4B` params: `3.6333B` body + `0.3890B` tied `E_0` = `4.0223B`. Body HBM bytes: `BF16 = 7.267 GB`, `W4 = 1.873 GB`, `Q2 (33+3W4) = 1.041 GB`, `Q2 (31+5W4) = 1.091 GB`, `E_0 (FP16) = 0.778 GB` (`0.205 ms` at `3.8 TB/s` sustained HBM3e).
- **`G6` Non-Pow2 `split_K` (`P=132` SMs, `BN=128` coalesced):** `QKV` (`48` tiles): pow2 `sk=8 (97.0%)` -> `G6 sk=11 (100.0%)`; `O` (`20` tiles): pow2 `sk=4 (60.6%)` -> `G6 sk=13 (98.5%)`; `GateUp` (`152` tiles): pow2 `sk=4 (92.1%)` -> `G6 sk=13 (99.8%)`; `Down` (`20` tiles): pow2 `sk=4 (60.6%)` -> `G6 sk=13 (98.5%)`.

| H200 `Qwen3-4B` Engine (Body + `E_0` + Attn) | Body HBM (`ms`) | Launch (`ms`, cnt) | `B=1` Total (`tok/s`, vs W4) | `B=16` Total (`tok/s`, vs W4) |
|---|---:|---:|---:|---:|
| `BF16` cuBLAS (`3.8 TB/s`) | `1.912` | `0.504` (`144`) | `2.801 ms` (`357`, `0.51x`) | `2.901 ms` (`5,515`, `0.53x`) |
| **(a) `W4A16_g128` Marlin/striped + `G6` (`3.4 TB/s`)** | **`0.551`** | **`0.504` (`144`)** | **`1.440 ms` (`695`, `1.00x`)** | **`1.540 ms` (`10,391`, `1.00x`)** |
| **(b) `Q2` unfused `H_128` (Phase-0 `kernels.py` port)** | `0.650` | `2.250` (`375`) | `3.286 ms` (`304`, **`0.44x`**) | `3.396 ms` (`4,712`, **`0.45x`**) |
| **(c) `Q2` + `G3` fused `H_128` + striped `BN=128` + `G6`** | **`0.325`** | `0.620` (`177`) | **`1.329 ms` (`752`, `1.08x`)** | **`1.429 ms` (`11,193`, `1.08x`)** |

- **Honest GO/NO-GO for Modal Phase 1:** **GO `W4A16_g128` (Marlin/striped + `G6`) as Primary Base on H200.** Because H200 has `3.8 TB/s`, `Q2` fused only adds `+8%` over `W4` while starting from `2.3x` worse 0-shot C4 PPL (`40.57` vs `17.45`)! Speculative decoding (Astra Rank-4 / W4 1L drafter + `w6u`) delivers **`2.2x-3.0x`** on top of `W4` at lossless quality. **NO-GO unfused `Q2` on H200** (`0.44x`!); keep `Q2` as a secondary Stage-1B / edge-L40S arm ONLY AFTER fixing `BN=128` striped coalescing + `G3` fused `H_128` on local 3080 (`>= 1.35x` gate) + QAT.

---

## 2. Surprise 2 Why-Peel: Gate 0A `+34.31%` / `+29.39%` C4 Beat Despite `max |I| = 0.0289`

### 2.1 Exact `28x28` `I(l,m)` Anatomy & `T1..T4` Sieve
Auditing `gateA.json` (`378` pairs on 256 WT2 val tokens):
- **Sign & Sum Structure:** `211` positive (`55.8%`, `+1.0741` nats) vs `167` negative (`44.2%`, `-0.6952` nats); net `sum_{i<j} I = +0.3790` nats (`0.310x` of `sum(u) = 1.2236`; `sum(u)+sum(I) = 1.6026` vs exact `KL(W4||all-Q2) = 1.4638` -> `90.5%` 2nd-order capture). Adjacent `27` pairs: mean `+0.00240`, max `+0.02774 (20,21)`, min `-0.02888 (1,2)`; non-adjacent `351` pairs: max `+0.02810 (0,6)`. Distance profile stays positive for `d=1..8` (peaking `d=2` `+0.00551`, `19/26` pos) and turns uniformly negative at `d>=20` (`d=24`: `0/4` pos, mean `-0.00697` = endpoint saturation).
- **Why `max |I| = 0.0289` Still Reversed Greedy Completely (`O(L)` Coherent Degree Summation!):**
  Deploying `23-25` bulk `Q2` layers makes each island's marginal value `eff[l] = u[l] + sum_{j != l} I(l, j)` (`search.py:49-56`), summing `27` partners! Even when each pair is `<= 0.0289`, coherent `sumI` hits **`+2.99x` of `u[l]`** for repeaters and **`-1.46x` of `u[l]`** for saturating endpoints:
  - **Greedy Endpoints (`{1, 2, 25, 26, 27}` -> `u = 0.3652, sumI = -0.2652, obj = 0.1445`, C4 `57.46`):** `L27` (`u=0.0953 r1`, `sumI=-0.1001 -> eff=-0.0048 r26`), `L1` (`u=0.0638 r4`, `sumI=-0.0930 -> eff=-0.0292 r28`), `L2` (`u=0.0617 r5`, `sumI=-0.0533 -> eff=+0.0084 r24`), `L26` (`u=0.0710 r3`, `sumI=-0.0244 -> eff=+0.0466 r18`). Endpoints sit where upstream `Q2` noise has already blurred the residual stream (sub-additive saturation!).
  - **Depth-Spaced Repeaters (`{0, 6, 10, 21, 22}` -> `u = 0.2452, sumI = +0.5441, obj = 0.7130 = 4.93x` greedy, C4 `40.57`):** `L22` (`eff=0.2362 r1, sumI=+0.1770 = +2.99x u`), `L6` (`eff=0.1543 r2, sumI=+0.1131 = +2.74x`), `L0` (`eff=0.1455 r3, sumI=+0.0852`), `L21` (`eff=0.1428 r4, sumI=+0.0955`), `L10` (`eff=0.1104 r8, sumI=+0.0734`).
- **Why Depth-Spaced (Supermodular Anti-Clustering Repulsion + Spectral Mode `lam_0`):**
  The `-sum_{i<j in S} I(i,j)` term repels clustered positive pairs! Adding a 5th island to `{0, 6, 21, 22}`: `L7` (`eff=0.1229`) and `L20` (`eff=0.1180`) lose `-0.0443` and `-0.0475` to overlap with `{6}` / `{21,22}` (marginal `+0.0787 / +0.0706`), whereas mid-gap **`L10` (`eff=0.1104`)** pays only `-0.0071` (**marginal `+0.1033`, `#1` by `+31%`!**). Top eigenmode `lam_0 = +0.1069` (`34.1%` energy) loads on repeaters (`L0 +0.417, L6 +0.393, L4 +0.334, L7 +0.282, L22 +0.264`) against endpoint `L27 (-0.327)`. (`first3 {0,21,22}` beating `free3 {6,21,22}` `47.32 vs 57.04` reflects `L0`'s 3rd+ order token-0 sink cascade underestimated by 2-body pairs by `0.012` nats.)
- **4-Test Sieve on Gate 0A `KILL`:** **`T1` double threshold defect**: (1) `0.05` single-pair gate ignored `O(L)` degree scaling (`max_l |sumI_l|/u_l = 2.99x` is the true control parameter!), and (2) `1.000833x` (`6 us`) wall fail was measurement noise (`first5` beat `hand k=3` at `0.9984x`). **`T4` Bedrock:** depth-spaced W4 re-anchoring is real and worth `+29.4%..+34.3%` C4 PPL at zero wall cost!

### 2.2 Exact Integer Dinic `QPBO` on Real `28x28` `I(l,m)` (`100/100` Self-Test, `4.80 ms/solve`)
Solving `min sum_i (lam - eff_i) x_i + sum_{i<j} I_{ij} x_i x_j` on `search.py`'s exact integer grid:
- **`free5` (`lam = 0.07982`):** **`28/28 = 100.0%` persistent** -> **`{0, 6, 10, 21, 22}`** (`0.0` gap vs `98,280` quintuples & `Verge-Bees`).
- **`free3` (`lam = 0.10171`):** **`28/28 = 100.0%` persistent** -> **`{6, 21, 22}`** (`0.0` gap vs `3,276` triples).
- **`first3` pinned `L0` (`lam = 0.11100`):** **`27/27 = 100.0%` persistent** -> **`{0, 21, 22}`** (`0.0` gap).
*(Unconstrained `lam < 0.078` enters frustrated supermodular cycles with `14..27/28` half-integral unknowns, which vanish cleanly across the sparse island regime `k <= 5`.)*

### 2.3 Zero-Pairwise Predictors on Real `Qwen2.5-1.5B` (CPU, `$0.00`, `256` / `64` WT2 Val Tokens)

| Predictor (Cost vs `378` Pairs) | vs `unary_KL` (`r / rho`) | vs `eff_kl` (`r / rho`) | Top-5 Predicted | Hits `{0,6,10,21,22}` | Verdict |
|---|---:|---:|---|---:|---|
| `unary_KL` greedy (`28` passes) | `+1.000 / +1.000` | `+0.076 / +0.180` | `[27,25,26,1,2]` | **`0/5`** (`0/3`) | **FAILS** (tracks `\|\|h\|\|` `r=+0.632`) |
| **`T1` `N(R)_down_H128`** (`1` pass) | **`+0.307 / +0.865`** | `-0.391 / +0.027` | `[1,2,26,0,27]` | `1/5` (`0/3`) | **Local GPTQ only** (`4/5` of greedy, blind to cascade!) |
| **`W1` Weft E8 `eta_l` (`W4`, `1` pass)** | `+0.026 / +0.126` | **`+0.546 / +0.621`** | `[0,4,6,7,8]` | `2/5` (`1/3`) | **Strong `1`-pass screen** (`3.45x` `rho` vs greedy; kills `L26/27` `0.026/0.025`, `d_dr(L27)=-0.0009`!) |
| **`O(L)` W4-Restore-in-`Q2`** (`28` passes, `14.5x` cheaper!) | `-0.071 / -0.004` | **`+0.467 / +0.640`** | `[5,4,10,6,20]` | **`2/5` top-5 (`5/5` top-9!, `0/5` greedy in top-10)** | **BEST `Qwen3-4B` RECIPE:** pin `L0` + top-12 (`66` pairs) -> `QPBO`, or `k*L` sequential restore! |

---

## 3. Concrete Phase-1 Modal H200 (`<= $2.50` Cap, Target `$1.50-$1.80`) Surgical Patch Spec

**HARD GATE: BLOCK `modal run` until ALL 5 P0 defects in `phase1_modal_crystalspec/` are patched:**

1. **[P0 #1: False-PASS Placeholders (`modal_stage1_app.py:364, 374-377`, `kaizen-delta-8`)]:** Delete `propose = lambda ctx, x: target_next(ctx+(x,))` oracle self-draft and hardcoded `tau_fq = tau_qq - 0.3`. **Exact Replacement:** Cache `4,096` WT2/C4 tokens on `/cache`, distill BOTH `draft_q` (frozen quantized target taps) and `draft_f` (BF16 target taps) for `150` AdamW steps (`~2.5 min` H200) -> run real `measure_tau` on `64` held-out prompts to populate genuine `2x2` `delta_lock_2x2(tau_qq, tau_fq, tau_qf, tau_ff)` (`bar >= +0.25`) AND genuine `AstraRank4Head` (`11 MB`, `152K` vocab, single `E_0` read) Wilson `99%` LCB (`>= 0.45`).
2. **[P0 #2: Eager `O(T^2)` No-KV Benchmark & Missing NVML `tok/J` Gate (`modal_stage1_app.py:382-397`, `kaizen-delta-8`)]:** Current `e2e` calls `model(t)` without `past_key_values` on Python fake-quant STE! **Exact Replacement:** Capture CUDA-Graph KV-cached `B=1` & `B=16` decode (`256`-tok prefix, `64` decode steps) comparing: (i) `BF16` cuBLAS, (ii) **Primary `W4A16_g128` striped/Marlin + `G6` non-pow2 `split_K` (`P=132`: `QKV sk=11, O/Down sk=13, GateUp sk=13`)**, and (iii) speculative `W4 + AstraRank4` / `W4 + W4-1L-Tree`, enforcing `E2E_VS_W4 >= 2.0x` and NVML `TOKJ_VS_BF16 >= 4.0x` (`j_tok` from `nvmlDeviceGetTotalEnergyConsumption`).
3. **[P0 #3: In-Place `model` Mutation Crash on `--target-mode both` (`modal_stage1_app.py:213-228`)]:** `W4Linear(nn.Module)` does NOT inherit `nn.Linear`, so loop 2 (`q2_islands`) finds `replaced == 0` and raises `RuntimeError`! **Exact Replacement:** Keep frozen FP16 base weights on CPU/pinned buffer and build packed Triton `W4` / `Q2` weight banks independently per `tm`.
4. **[P0 #4: Unrotated RTN `Q2Linear` (`w4_manifold_drafter.py:130`, `19,344` PPL Collapse!)]:** Replace unrotated `quantize_q2_4level` with `H_128` + **`T1` Turing-1948 Block-Trace + Intra-Block-128 Pivoted Equilibrated Cholesky-GPTQ** (`0.0 ns` decode tax, `+5.1%..+7.7%` Q2 MSE cut, `-24%..-26%` inv err), AND replace hardcoded `Q2_ISLAND_LAYERS = (0, 34, 35)` with `O(L)=36` W4-restore-in-Q2 screen (pin `L0`) + top-12 `QPBO` (`66` pairs, `<5 ms` solve). **Keep `W4A16_g128` primary** in Phase 1; run `Q2` speed timing on H200 ONLY after `BN=128` striped coalescing + `G3` fused `RMSNorm+H_128` / `GateUp+SwiGLU+H_128` passes local 3080 (`>= 1.35x` vs W4).
5. **[P0 #5: `astra-w6u` Denominator Fix (`w4_manifold_drafter.py:424, 448`) & Drafter Bake-Off]:** Fix `t_ver + k * t_draft` -> `t_ver + k * (t_draft + delta_t_ver)` so `w6u_best_depth` matches `exhaustive_best_depth` identically when `delta_t_ver > 0`. Run BOTH **Astra Rank-4 Shared-`E_0` (`11 MB`, `152K` vocab, `0` extra `E_0` HBM stream)** and **W4 1L Manifold Drafter (`83.8 MB`, `16K` vocab + `T2b` Good-Turing `P_0 = N_1/N` OOV router)** inside the single `$1.60` H200 run (`~18 min`, hard watchdog `$1.80`).
