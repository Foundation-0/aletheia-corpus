# SOP-27 Why-Peel: `LPI-324b/325b` GPU V2 CUDA-Graph Async Hardware MCP (`sm_86`)

**Audited primary artifacts (read-only, CPU-only):** `gpu_async_hardware_mcp/{GPU_ASYNC_HARDWARE_MCP_V2_REPORT.md,sm86_passive_mcp_v2_cudagraph.py,async_telemetry_daemon_v2.py,replay_v2.json,gpu_live_trace_v2.json}` (`trace_sha256=e7403250c940...`, `60` windows, `21,010` steps, `468` live telemetry samples).

---

## 1. Stage 1-4 Synthesis & T1-T4 False-Bedrock Sieve

V2 confirmed our V1 Why-Peel prediction (`0.50-0.65 / 0.52-0.67 / 0.86-1.01 ms` vs measured Adaptive `0.409 / 0.554 / 0.900 ms`, `9.13x / 7.03x / 3.60x` Dense, `<= 0.041%` policy tax, `0 B` exit alloc), proving V1's `3.70 ms` wall was `100%` launch starvation. The remaining V2 `PARTIAL` anomalies peel cleanly across T1, T3, and T4:

| V2 Anomaly | Tier | Exact Mechanism (`file:line`) & Verified Trace Numbers | Repair / Disposition |
| :--- | :---: | :--- | :--- |
| **`B = 1` `Shuffled Null` (`0.3863 ms`) beat `MCP` (`0.4086 ms`, `+22.37 us`) & cool mix diverged (`2522/3110 = 81.1%` vs `1654/2939 = 56.3%`)** | **T1 (Simpson's Paradox + Zero-Hysteresis Limit Cycle)** | **Sign reverses in BOTH regimes!** Within normal `(14,8)`: `MCP 0.4614` vs `Null 0.4645 ms` (`-3.10 us`, `MCP` faster). Within cool `(10,4)`: `MCP 0.3651` vs `Null 0.3662 ms` (`-1.13 us`, `MCP` faster). Kitagawa-Oaxaca on per-step wall (`+22.41 us`): **`+24.15 us` (`107.8%`) regime-mix confound** + **`-1.74 us` true `MCP` win**. Caused by cold power ramp crossing exact `SEIG-5` Riccati threshold `P_crit = 74.40 W` (`async_telemetry_daemon_v2.py:13-14,54-55`) at end of `w04 Null` (`seq=133`), giving adjacent `w05 Null` `820/820` cool steps, whose own power drop (`76.74 -> 72.37 W`) un-tripped the zero-hysteresis threshold at `seq=140` (`23 ms` into `w06 MCP`), saddling `w06 MCP` with `600/662` slow normal steps (`+96.3 us`/step). | Add Schmitt hysteresis (`0.98` enter / `0.92` exit), pre-warm `>= 2 s`, and pair regimes via step-level A/B interleaving. |
| **`B = 8` (`+3.65 us` wall / `+4.62 us` ev) & `B = 32` (`+6.61 us` wall / `+4.34 us` ev) `Null` beat `MCP` at `100%` cool** | **T1 (`0x4` DVFS Carryover) + T4 (Identical Graph)** | `sm86_passive_mcp_v2_cudagraph.py:283` shares the **exact same CUDA graph handles** (`replays[MCP] == replays[NULL]`). At `B=32`, pooled **median** `event_ms` is bit-identical (`0.878592 vs 0.878592 ms`, `0.000 us`); `97%` of the `+4.34 us` event gap is ONE `~120 ms` post-`Dense` `0x4` power-cap transient at `w50` (`blk=2 MCP`, `seq 404..406: 1.0114 -> 0.9430 -> 0.8896 -> 0.8791 ms`, `+16.21/4 = +4.05 us`) + `+2.23 us` host stall (`w59` `30.4 us`). At `B=8`, `0x4` `SW_POWER_CAP` (`~1 ms` boost loop vs `50 ms` NVML lag) carries boundary dips from `w22/w25/w38` straight into `w23/w26/w39`; clean `blk=2` ties (`0.5356 vs 0.5354 ms`, `0.04%`). | T4 truth: equal-budget random weights CANNOT separate `MCP` from `Null` on latency; need real trained checkpoint quality axis (`LPI-325c`). |
| **`Fixed (14,8)` missed `B = 8` (`0.720 ms > 0.67`) & `B = 32` (`1.262 ms`, `2.56x < 3x`)** | **T1/T3 (3 Self-Inflicted Kernel Regressions)** | (A) `:128-134` splits FP32 inputs into **`2x` sequential FP16 `tl.dot` calls** (`hi`+`lo`) + FP32 `self.out` (`:240`), slowing V2 `Full Triton` vs V1 by **`1.42x` at `B=8`** (`1.797 -> 2.552 ms`) and **`1.20x` at `B=32`** (`3.351 -> 4.018 ms`, slower than `Dense` `3.220 ms`!), while V2 `B=1` GEMV got `1.34x` faster (`1.693 -> 1.263 ms`). (B) `:262-265` sets `bn=128` at `B=32` -> **`32` CTAs on `48` SMs (`33.3%` of GPU idle!)**. (C) `:97-102,261` `_project_u[(b*rank,)]` launches `256` CTAs/layer streaming `268.4 MB` logical loads (`12.8x` amplification over `21.0 MB` unique `X+U`), exploding `R=8` cost to `0.230 ms` (`18.4%` of `Fixed14`). | Drop `2x` FP32 split to native FP16 MMA (matching Dense's `0.002` L2 tolerance), set `bn=64` (`64` CTAs / split-K `96`), tile shared-`X` `_project_u`. |

---

## 2. Exact Telemetry Equations: Why `Shuffled Null` Won All 3 Batches

1. **Riccati Power-Threshold Equation (`async_telemetry_daemon_v2.py:13-14,39-55`):**
   On channel `i = 2` (`power_w / 80`), `q = DRIFT[2] = 0.0016` and `r = NOISE[2] = 0.0064`. Steady-state scalar Kalman variance satisfies `d_inf^2 + q*d_inf - q*r = 0`, yielding exact `d_inf = (-0.0016 + sqrt(0.0016^2 + 4*0.0016*0.0064))/2 = 0.002498`, `sigma_inf = 0.049985 ~= 0.0500`. Thus `upper = mean_p + sigma_p >= 0.98` fires at `mean_p >= 0.9300`, i.e., **`P_crit = 74.40 W` with zero hysteresis**.
2. **`B = 1` Exact Kitagawa-Oaxaca Decomposition (Simpson's Paradox):**
   Let `p_M = 1654/2939 = 0.5628`, `p_N = 2522/3110 = 0.8109`, per-step wall means `w_0^M = 0.461424`, `w_0^N = 0.464519`, `w_1^M = 0.365083`, `w_1^N = 0.366210 ms`:
   - `Delta_total = w_bar^M - w_bar^N = +22.41 us` (`replay_v2` `(finish-start)/N`: `+22.37 us`).
   - `Delta_mix = (p_M - p_N) * ((w_1^M + w_1^N)/2 - (w_0^M + w_0^N)/2) = (-0.2481) * (-97.33 us) = +24.15 us` (**`107.8%` of the gap**).
   - `Delta_within = ((p_M + p_N)/2)*(w_1^M - w_1^N) + (1 - (p_M + p_N)/2)*(w_0^M - w_0^N) = -1.74 us` (**`MCP` is faster in BOTH regimes** due to contiguous L2 routes `(8i+j)%64` and `-0.054 us` cheaper `table=0` read).
   - Trace trigger chain: `w03 MCP` (`58.6 W`, `0/649` cool) -> `w04 Null` crosses `74.40 W` at `seq=133` (`76.74 W`, `upper=0.9900`, `72/660` cool) -> adjacent `w05 Null` (`ORDER[0]->[1]`) runs `820/820` cool -> lightweight `(10,4)` drops power to `72.37 W` (`upper=0.9743 < 0.98`) at `seq=140` (`23 ms` into `w06 MCP`) -> `w06 MCP` suffers `600/662` normal steps before `w07..w09` reheat the GPU past `74.40 W` at `seq=164` (`w10 MCP`).
3. **`B = 8` & `B = 32` Temporal Carryover (`100%` Cool, `0` Route Effect):**
   - `B = 32`: `blk 0/1/3` tie (`+0.09 / +0.15 / +1.15 us` ev; pooled median `0.878592 == 0.878592 ms`). Single post-`Dense` transient at `w50` (`seq 404..406`: `1.0114 -> 0.9430 -> 0.8896 -> 0.8791 ms`) accounts for `+4.05 / +4.34 us` (`93%`, `+4.20 us` vs steady-state = `97%`) of event gap; host `wall - ev` jitter (`w59` `30.4 us`, `w50` `25.5 us`) adds `+2.23 us`.
   - `B = 8`: `0x4` (`SW_POWER_CAP`) `~1 ms` hardware DVFS loop aliases `20 Hz` NVML (`sm_mhz` lags `100-200 ms`). Boundary steps prove temporal continuity across window edges: `w25 Null` jumps to `0.5421 ms` at `seq=260` (`72 C` onset) -> hands `0.5434-0.5442 ms` to `w26 MCP`; `w38 Null` climbs to `0.5399 ms` at `seq=338` -> hands `0.5455-0.5495 ms` to `w39 MCP`; `w22 Fixed14` (`0.7352 ms`) hands `0.5628 ms` to `w23 MCP` (which settles to `0.5355 ms` before `w24 Null`); clean `blk=2` ties (`0.5356 vs 0.5354 ms`).

---

## 3. Exact `Fixed (14,8)` Wall Breakdown & `sm_86` Roofline Crossovers (`K*`, `B*`, `N*`)

Decomposing `T_ev(K, R) = T_floor + (K/64)*T_full + T_rank(B, R)` across `Full(64,0)`, `Fixed14(14,8)`, `Cool(10,4)`:

| Batch | `Dense` ev | `Full` ev (`V2/V1`) | `Fixed14` ev (`wall`) | `bulk14` (`14/64`) | `R = 8` est | `T_floor` (`~65` launches) | Grid (`48` SMs) | `_project_u` amp |
|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `1` | `3.712 ms` | `1.263 ms` (`0.75x`) | `0.450 ms` (`0.464`) | `0.276 ms` (`61%`) | `0.036 ms` | `0.139 ms` | `128` CTAs (`2`w, `89%` wave) | `1.78x` (`8.4 MB`) |
| `8` | `3.881 ms` | `2.552 ms` (`1.42x`) | `0.705 ms` (`0.720`) | `0.558 ms` (`79%`) | `0.015 ms` | `0.132 ms` | `128` CTAs (`2`w, `50%` M-pad) | `8.00x` (`67.1 MB`) |
| `32` | `3.220 ms` | `4.018 ms` (`1.20x`) | `1.247 ms` (`1.262`) | `0.879 ms` (`71%`) | `0.230 ms` | `0.139 ms` | **`32` CTAs (`66.7%` SM fill!)** | **`12.80x` (`268.4 MB`)** |

- **Why `Fixed (14,8)` missed:** At `B=8`, `2x` FP32-split MMA inflated `bulk14` by `+0.165 ms` over V1's single-MMA rate (`0.393 -> 0.558 ms`), pushing wall to `0.720 > 0.67 ms`. At `B=32`, `2x` split (`4.018 ms` `Full`, only `8.55 TF/s`) + `32/48` SM underfill + `268.4 MB` `_project_u` L2 thrash (`0.230 ms`) pushed `Fixed14` to `1.262 ms` (`2.56x < 3x`).
- **Exact Active-Tile Crossover `K*(S)` at `B = 32`:** `T_sparse(K) = extra14 + (K/64)*T_full <= T_dense / S` (`extra14 = 0.379 ms` wall):
  - **`K*(1x) = 45.3 / 64` (`alpha* = 0.708`)**, **`K*(3x) = 11.1 / 64` (`alpha* = 0.173`)**. Directly explains why `Fixed14` (`14 > 11.1`) failed `3x` (`2.56x`) while `Cool10` (`10 < 11.1`) passed (`3.60x`).
- **Exact Batch Crossover `B*(S)` (Two-Ridge Roofline on `80 W` `sm_86`):**
  - `Dense cuBLAS` (`AI = B` FLOP/B, `BW_eff = 332 GB/s`, `P_TC ~ 37-40 TF/s` FP16/FP32-acc) stays flat BW-bound (`~3.22 ms`) up to **`B_dense_ridge = P_TC / BW_eff ~= 110-120`**.
  - V2 Triton turns compute/unpack-bound already at `B ~ 2-4`, scaling linearly for `B in [8, 115]` as **`T_fix14(B) = 0.540 + 0.02256*B ms` (wall)** (`0.525 + 0.02258*B` ev). Thus speedup `T_dense / T_fix14` drops monotonically to its **worst minimum right at `B_dense_ridge ~ 115`**:
    - V2 drops below `3x` at **`B*(3x) = 23.9`**, hits `1x` breakeven at **`B*(1x) = 119.5`**, and asymptotes (`B >> 120`) to `47.5 / 38 ~= 1.25x` (vs ideal `64/14 = 4.57x`).
- **Exact Dimension Crossover `N*(S)` (`L = 32, alpha = 14/64, R = 8`, solving `(a_d/S - a_s)*N^2 - b_s*N - c_s = 0`):**
  - `B = 1`: `N->inf` ceiling `13.44x`, **`N*(1x) = 729`**, **`N*(3x) = 1,467`**.
  - `B = 8`: `N->inf` ceiling `6.95x`, **`N*(1x) = 523`**, **`N*(3x) = 1,303`**.
  - `B = 32` (V2): `N->inf` ceiling `3.66x`, **`N*(1x) = 1,254`**, **`N*(3x) = 6,545`** (`4096 < 6545` mathematically blocks `3x`!).
- **Predicted Post-Repair V2.1 Envelope (single FP16 MMA + `bn=64` / split-K `96` CTAs + tiled shared-`X` `_project_u`):**
  `Full(B=32) ~ 1.7-2.0 ms`, `Fixed14(B=32) ~ 0.55-0.65 ms` (**`5.0x-5.9x` vs Dense**), shifting `K*(3x) -> ~29/64`, `B*(3x) -> ~85-100`, and `N*(3x) -> ~1,800`.

---

## 4. `LPI-325c` Bare Operator & Falsifiable Kill-Gates (Real Trained 2-Bit / Ternary LLM)

Because synthetic random weights lack spectral/activation structure, equal-budget `MCP` vs `Shuffled Null` has **zero** separability on latency alone (T4). `LPI-325c` MUST evaluate on a real trained 2-bit/ternary LLM checkpoint (`D in [2048, 4096]`, e.g., `SiliQwen-2.0` / `BitNet-b1.58` / `SiliGemma`) with both **quality** and **repaired latency/EDP** gates:

- **Bare Operator (`LPI-325c`):** For each calibrated linear projection `ell = 1..L`:
  `y_ell = (sum_{t in S_ell(x, s_t)} x_{[:, I_t]} Q_{ell, t}) * gamma_ell + (x U_{ell, :R(s_t)}) V_{ell, :R(s_t)}^T`
  where `Q_ell in {-1, 0, +1}^{D x D}` is packed 2-bit bulk partitioned into `K = 64` input-channel strips `I_t` (Hessian/magnitude-grouped), `(U_ell, V_ell)` (`R in {4, 8}`) is the calibrated SVD residual of `W_ell - Q_ell`, and active router `S_ell(x, s_t)` picks top-`K_act(s_t)` strips (`14` normal, `10` cool) via input-dependent strip score `s_t(x) = ||x_{[:, I_t]}||_2 * g_{ell,t}` (or trained low-bit / `hermitian_group8_64_rope` key-band gate), steered by `SEIG-5` async telemetry with **Schmitt hysteresis (`0.98` enter / `0.92` exit)**.
- **Unconfounded Timing Protocol:** Warm GPU `>= 2 s` before measurement; compare `Active MCP` vs `Shuffled Null` (random mask permutation at identical `(K_act, R)`) via **step-interleaved paired A/B replays** inside the same `50 ms` clock epoch so neither regime-mix Simpson's paradox nor `0x4` DVFS carryover can confound latency.
- **Falsifiable Kill-Gates (ALL 4 mandatory, 0 waivers):**
  1. **`KG-325c-1 (Anti-Null Quality Gate: Kills Sham Routing)`:** On held-out WikiText-2 / C4 + reasoning eval (disjoint from calibration), at identical `(K_act, R)` and matched cool fraction (`|p_cool(M) - p_cool(N)| <= 0.01`): `Active MCP` MUST reduce perplexity by **`>= 30%` relative vs `Shuffled Null`** (`(PPL_null - PPL_mcp)/PPL_null >= 0.30`) and cut KL-to-Dense by **`>= 50%`**, beating `100/100` random-mask draws (exact permutation `p < 0.01`, Holm-corrected), while staying within **`<= +5%` relative PPL** (or `KL <= 0.15` nats/tok) of `Full 64/64` 2-bit baseline.
  2. **`KG-325c-2 (Repaired Latency + EDP Gate):** Under CUDA Graphs with the 3 kernel fixes (native FP16 MMA, `>= 48` CTAs at `B=32`, tiled shared-`X` `_project_u`), BOTH `Fixed (14,8)` AND `Adaptive MCP` MUST achieve **`>= 3.0x` wall speedup AND `>= 4.0x` EDP reduction vs `Dense cuBLAS`** at every `B in {1, 8, 32}`, with active routing overhead **`<= +5%` wall** over step-interleaved equal-budget `Shuffled Null` (`read_tax <= 0.1%`).
  3. **`KG-325c-3 (SEIG-5 Hysteretic Graceful Degradation):** Under live thermal/power switch `(14,8) -> (10,4)` with `0.98 / 0.92` Schmitt hysteresis (`<= 2` transitions per stress cycle, zero 1-tick chatter), wall latency MUST drop **`>= 15%`** while held-out PPL degrades **`<= +10%`** vs `(14,8)` (still beating `Shuffled Null (10,4)` by `>= 30%` relative PPL).
  4. **`KG-325c-4 (Safety & Deterministic Replay):** `0` NVML hardware fault bits (`0xc8`), `allocated_exit = 0 B`, `post_exit < 50 MiB`, `peak_vram < 4096 MiB`, and 3-mode isolated CPU replay (`CUDA_VISIBLE_DEVICES=""`) passing `100%` planted faults with bit-identical stdout.
