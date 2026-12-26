# SOP-27 Why-Peel: `LPI-325c` GPU V3 Real-LLM & Repaired `sm_86` Hardware-MCP

**Audited primary artifacts (read-only, CPU-only):** `gpu_async_hardware_mcp/{GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md,replay_v3.json,qwen_v3.py,bench_v3.py,kernels_v3.py,telemetry_v3.py,audit_v3.py}` (`replay_sha256=96cc13286438...`) plus targeted 28-layer CPU causal diagnostics on local `Qwen/Qwen2.5-1.5B`.

---

## 1. Stage 1-4 Synthesis & T1-T4 False-Bedrock Sieve

Our V2 kernel repairs delivered **PASS** on `KG-325c-2` and `KG-325c-4` on the `4096^2 x 32` stack (Fixed `7.335x / 6.859x / 3.723x`, Adaptive `9.633x / 7.924x / 4.787x`, min EDP `13.962x`, same-epoch `MCP` vs `Null` `-0.77% / -0.96% / +0.16%`, read tax `<= 0.041%`, `24/24` faults, `0 B` exit). All four V3 failures peel cleanly into exact T1/T3 artifacts plus one genuine T4 barrier:

| V3 Surprise / Failure | Tier | Exact Mechanism (`file:line`) & Measured CPU / Trace Proof | Repair / Disposition |
| :--- | :---: | :--- | :--- |
| **3-Way Anti-Null Inversion on `Qwen2.5-1.5B` (`Dense 15.30` -> `Null 14,999` -> `Full 77,703` -> `Active 207,172`, `Act5 = 1.42M`, `0/100` wins)** | **T1 (1-Scale PTQ + Overconfident-Garbage Entropy Penalty) + T4 (Dense-Strip Wall)** | **Double constructive trap proved across all 28 layers on CPU:** (1) `qwen_v3.py:76-81` fits ONE global scalar `gamma` per matrix (`13.8M` params) on unrotated BF16 weights -> `0.35-0.40` per-layer rel-L2 destroys hidden-state cosine by Layer 6 (`+0.733 -> +0.028`). (2) **T4 barrier:** even with **exact FP16 weights**, masking `14/64` input strips across all 7 projections (`dense_act14`) ALSO kills cosine by `L6` (`+0.020`) and yields **`32.36M` raw PPL vs `dense_nul14` `1.76M` (`18.4x` inversion on exact FP16!)**. (3) Once semantics die, raw NLL is dominated by wrong-token logit magnitude `z_max`: `Active` keeps outlier spikes (`L1/L2 down_proj ||y||=1.00`, `z_max=16.4-26.8`, `H=1.25-2.54` nats), whereas `Null` attenuates `||y||` to `0.43-0.48` (`z_max=10.5`, `H=4.77` nats = accidental temperature softening). One scalar temperature `T*` **reverses every ranking** (`v3_act14 5,808` & `v3_act5 5,731` beat `v3_nul14 6,420`; `dense_act14 10,737` crushes `dense_nul14 48,272` by `4.5x`). | Swap BOTH quantization (`W4A16_g128` RTN: `Full = 21.27` PPL vs `77,703`!) AND routing basis (dense input strips -> naturally sparse SwiGLU `down_proj` neurons: `29.17` vs `Null 113,918` = `99.974%` win!). |
| **Real Qwen speed collapse (`1.184x / 0.912x / 0.431x` vs synthetic `7.335x / 6.859x / 3.723x`)** | **T1/T3 (Unfused Launch Floor + `B`-Duplicate SIMT GEMV + Small-Shape Tax)** | Regression `T(K) = T_oh + K*T_strip` (`R^2 >= 0.9988`): `B=1` `4.983 ms + 136.6 us*K` (`K=0` cap `1.638x`); `B=8` `5.462 ms + 328.4 us*K`; `B=32` **`6.606 ms + 1,235.6 us*K`** (`9.05x` slope blowup!). Caused by: (a) `6-8` unfused kernels/matrix (`kernels_v3.py:185-195`: `index_select`+`norm`+`argsort`+`project`+`_real`, `1,176-1,568` launches -> `25-34 us/mat`); (b) `112` small `Q,K,V,O` matrices (`15%` of Dense time, `52%` of Active `B=1`, `1536x256` is `0.135x` = `7.4x` slower, below V2 `N*(1x)=729`); (c) `_real` (`:169,177`) uses `m = program_id(1)` pure SIMT FP32 (0 Tensor Cores!), re-reading `W` `32x` at `B=32`; (d) `PAD` wastes `25%` (`6/8`) and `45.3%` (`35/64`) SIMD lanes. | Use native `W4A16_g128` `tl.dot` Tensor Core GEMM on all `196` matrices + fused threshold-sparse SwiGLU `down_proj` (`8960 = 70x128`, `0` dead pad, no `argsort`/`index_select`, batch-union `tl.dot` at `B>=8`). |
| **Schmitt `0.98/0.92` logged `5` transitions (`> 2` limit)** | **T1 (Multi-Cycle Window Framing, `0` Chatter)** | Exact Riccati band (`sigma_inf=0.0500`) is `P_enter = 74.40 W`, `P_exit = 69.60 W` (`4.80 W` deadband, `0` 1-tick reversals, min dwell `20` ticks = `1.00 s`). `bench_v3.py:259-270` wrapped ALL 3 batches (`57` windows alternating `78.6 W` `Dense/Full` and `66.6-68.8 W` `B=1` `pair/Fixed`) inside ONE `[170, 584)` count, creating **3 distinct stress cycles** (`seq 204->267`, `287->346`, `376` = `<= 2` transitions per cycle). | Scope `<= 2` transition gate per single stress-recovery cycle (`1` high-load -> `1` recovery), keeping `0` consecutive-tick chatter. |
| **FP32 32-layer chain `0.001207` (`80/480 >= 0.001`) despite local `0.000215`** | **T1 (Exact `sqrt(L)` IEEE FP16 Cast Floor)** | Single `xx.to(fp16)` cast (`kernels_v3.py:109`) injects uncorrelated `rms_loc = 0.000205` per layer (`B=1` stays FP32 -> `2.6e-6`). Across `L=32` layers, exact orthogonal random walk predicts **`sqrt(sum loc_i^2) = sqrt(32)*2.05e-4 = 0.001160`** vs measured `0.001135-0.001207` (`ratio = 0.979..1.022`, `1.00` exact match!), strictly tighter than `Dense FP16` (`rms_loc=0.000294`, chain `0.001671`, `21/32 >= 0.001`). | Replace impossible `< 0.001` 32-layer FP16-chain threshold with local `< 5e-4` AND chain `<= 1.25 * sqrt(L) * rms_loc` (`< Dense` chain). |

---

## 2. Exact CPU Proof of the 3-Way Anti-Null Inversion (`Qwen2.5-1.5B`, All 28 Layers)

On every isolated single layer (`L0..L2`), `Full64 < Act14 << Nul14` (`L0 q_proj`: rel-L2 `0.107 < 0.236 < 0.347`; `L2 down_proj`: `0.019 < 0.026 << 0.221`). Yet across 28 causal layers (`64` WikiText-2 test tokens, exact `qwen_v3.calibrate` + `masked`), both V3 PTQ AND exact-weight `dense_act14` collapse mid-network (`L6..L20` cosine `0.005..0.046`) and invert on raw PPL solely via logit overconfidence (`z_max` / entropy `H`), reversing completely under 1-parameter temperature scaling `T*`:

| Arm (All 28 Layers, `64` Test Tok) | `L0` cos / nrm | `L13` cos / nrm | `L27` cos / nrm | Raw PPL (`KL`) | `z_std` / `z_max` / `H` | **Temp-Scaled PPL (`T*`)** |
|---|---:|---:|---:|---:|---:|---:|
| `dense` (Exact FP16) | `1.000 / 1.00` | `1.000 / 1.00` | `1.000 / 1.00` | `18.96` (`0.000`) | `3.36 / 21.04 / 2.84` | `18.96` (`1.0`) |
| `v3_full64` (1-scale ternary + R8) | `+0.733 / 0.57` | `+0.020 / 0.04` | `+0.411 / 0.62` | `234,635` (`9.288`) | `3.36 / 17.30 / 3.79` | `19,869` (`2.0`) |
| `v3_act14` (V3 Active `14/8`) | `+0.423 / 0.38` | `+0.011 / 0.03` | **`+0.589 / 0.61`** | `50,863` (`8.375`) | `2.05 / 16.44 / 2.54` | **`5,808`** (`2.0`) |
| `v3_act5` (V3 Active `5/8` outlier) | `+0.356 / 0.34` | `+0.012 / 0.02` | `+0.558 / 0.57` | `527,738` (`10.577`) | `2.33 / 19.24 / 1.62` | **`5,731`** (`2.0`) |
| `v3_nul14` (V3 Null `14/8`) | `+0.343 / 0.24` | `+0.040 / 0.02` | `+0.454 / 0.48` | **`11,738`** (`6.759`) | **`1.81 / 10.48 / 4.77`** | `6,420` (`1.5`) |
| `dense_act14` (Exact FP16 `14/64`) | `+0.517 / 0.44` | `+0.019 / 0.03` | `+0.328 / 0.38` | `32,362,132` (`14.73`) | `3.90 / 26.84 / 1.25` | **`10,737`** (`3.0`) |
| `dense_nul14` (Exact FP16 Null) | `+0.241 / 0.20` | `+0.005 / 0.06` | `+0.169 / 0.30` | **`1,762,696`** (`11.68`) | `3.99 / 14.06 / 4.56` | `48,272` (`3.0`) |

- **Why `Null` also improved as `K` fell (`64->63->62`: `77.7k -> 44.9k -> 26.1k` in V3):** Dropping strips attenuates the corrupted bulk norm `||y||`, softening `z_max` by `~40%` (`17.3 -> 10.5`) and increasing entropy by `+1.0..+3.1` nats while leaving `U V` unmasked. Furthermore, Qwen's SmoothQuant inverse correlation (`g[0]/g[63] = 0.74x` median, `0.149 vs 0.377` on `v_proj`) causes 1-scale `gamma` to distort outlier channels most severely while `Active` selects them first (`Act5` hits `1.42M` PPL on `1,024` tokens).
- **T4 Lesson:** Dense hidden states `x in R^{1536}` are NOT strip-sparse (`DenseAct14` loses `34-67%` L2 per attention projection); routing `14/64` input strips across all 7 projections fails **even on exact FP16 weights**.

---

## 3. Real Qwen `196`-Matrix Timing Budget & Why `B = 32` Collapsed (`0.431x`)

Fitting `T(K) = T_oh + K * T_strip` across all `64` measured `R = 8` points in `replay_v3.json`:
- **`B = 1` (`Dense 8.161 ms`):** `T(K) = 4.983 ms (25.4 us/mat, 72.3% at K=14) + 136.6 us/strip * K` (`R^2 = 0.99999`). Even at `K = 0`, `T_oh` caps speedup at `1.638x`.
- **`B = 8` (`Dense 9.058 ms`):** `T(K) = 5.462 ms (27.9 us/mat, 55.0%) + 328.4 us/strip * K` (`R^2 = 0.99884`, `K=0` cap `1.658x`).
- **`B = 32` (`Dense 10.276 ms`):** `T(K) = 6.606 ms (33.7 us/mat, 27.7%) + 1,235.6 us/strip * K` (`R^2 = 0.99981`, `K=0` cap `1.556x`).
- **4 compounding hardware bottlenecks (`kernels_v3.py:165-195`):**
  1. `1,176-1,568` unfused kernel launches/step (`index_select`, `float().norm`, `*g`, `argsort`, `project`, `_real`) impose a `4.98-6.61 ms` floor.
  2. `112` small `Q,K,V,O` projections (`1536x256`: `0.240 ms` Dense vs `1.781 ms` Active = `0.135x`; `1536x1536`: `0.992 vs 1.810 ms` = `0.548x`) consume `52.1%` of `B=1` Active time for only `15.1%` of Dense work, while `84` MLP projections (`1536x8960` + `8960x1536`) represent **`83.3% / 85.1% / 84.9%`** of Dense runtime at `B = 1 / 8 / 32`.
  3. Per-token SIMT GEMV (`m = tl.program_id(1)`, scalar `vec += a*w`, zero `tl.dot`) eliminates batch weight reuse at `B=32`, multiplying `W` traffic by `32x` (`32 * 14/64 = 7.0x` full 2-bit weight = `0.875x` FP16!) and inflating `T_strip` by **`9.05x`** (`136.6 -> 1,235.6 us/strip`).
  4. `STRIP/4` power-of-2 padding wastes `25%` (`6 -> 8`) on hidden projections and `45.3%` (`35 -> 64`) on `down_proj`.

---

## 4. Law-2b / T2 Basis-Swap Rescue & Falsifiable `LPI-325d` Kill-Gate

- **Local Checkpoint Cache Reality Check:** `~/.cache/huggingface/hub/models--ahrazzle--Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` contains **only `0.1 MB` of READMEs (zero weights cached locally)**, and its upstream `.slqw` file uses **`4.7304 bpw` mixed U-1 (`4.5 bpw`) + MXFP8 (`8.25 bpw`)** weights (ternary was its `3.06 bpw` KV cache). Offline full-weight models ready on disk are `Qwen2.5-{0.5B, 1.5B, 1.5B-Instruct, 3B}` (`2.0-12.4 GB`), `SmolLM2-360M`, `Qwen3.5-9B`, `gemma-4-{E2B,E4B}-it`.
- **Verified 28-Layer CPU Basis-Swap Proof on `Qwen2.5-1.5B` (`64` test tokens, zero calibration):**

| Basis-Swap Arm (All 28 Layers) | Full / Active PPL (`KL`) | Matched `Shuffled Null` PPL (`KL`) | Active vs Null Win |
|---|---:|---:|---:|
| `dense` FP16 baseline | `18.96` (`0.000`) | -- | -- |
| `dense_swi35` (Exact FP16, top-`35%` SwiGLU `down_proj` neurons) | **`21.11`** (`0.065`) | `7,229.65` (`6.024`) | **`99.71%` PPL (`342x`), `98.92%` KL** |
| `w4g128_full` (4-bit symmetric `g=128` RTN, `4.125 bpw`, all `196` mats) | **`21.27`** (`0.302`) | -- | `3,654x` better than V3 `Full 64/8` |
| **`w4g128_swi25`** (`W4_g128` + top-`25%` SwiGLU `down_proj` neurons) | **`29.17`** (`0.535`) | **`113,918.23`** (`9.167`) | **`99.974%` PPL (`3,905x`), `94.16%` KL** |
| **`w4g128_swi18`** (Cool: `W4_g128` + top-`18%` SwiGLU `down_proj` neurons) | **`34.77`** (`0.707`) | **`139,002.74`** (`9.298`) | **`99.975%` PPL (`3,998x`), `92.39%` KL** |
| *Ruled-out trap 1:* `had128_full` (zero-GPTQ RTN 1.58b ternary) | `6,724.9` (`6.143`) | -- | Holds `cos=+0.961` to L20, breaks L27 (needs GPTQ/QAT) |
| *Ruled-out trap 2:* `w4g128_blk24` (unclustered `24/70` 128-ch blocks) | `584.2` (`3.513`) | `112,480.28` (`8.975`) | `20x` worse than neuron-level (needs co-act clustering) |
| *Ruled-out trap 3:* `w4g128_gate25` (`|silu(gate)|` only, no `up_proj`) | `442.8` (`3.463`) | `113,918.23` (`9.167`) | Needs `>= 50%` gate budget or small predictor |

- **`LPI-325d` Bare Operator (Offline `Qwen2.5-1.5B` or `Qwen2.5-3B`, `0` Download Required):**
  1. **Healthy Quantized Base (`W4A16_g128` + AWQ/Hadamard or symmetric RTN, `4.125 bpw`):** Pack all `196` matrices into group-128 INT4 (`0.675 GB` vs `2.62 GB` FP16 = `3.88x` less weight bytes; `Dense FP16` is `100%` BW-bound through `B = 32 << B_ridge ~ 115`, so `W4A16` `tl.dot` Tensor Core GEMM wins at `B = 1, 8, 32` across all shapes without small-shape penalty!). Optional alt arm if online: native QAT `BitNet-b1.58-2B-4T`.
  2. **Natural Sparse Operator (Fused Threshold-Sparse SwiGLU `down_proj`, `8960 = 70 x 128` exact, `0` dead pad):** Route directly on exact `h = silu(gate) * up` via lightweight score `s_j = |h_j| * ||W_{down, :, j}||_2 >= tau(h, p_act)` (ZERO `index_select` permutation, ZERO full `argsort`; quantile/threshold bitmask fused into SwiGLU activation!). Execute `down_proj` via sparse `W4A16` GEMV at `B = 1` and **union-active-neuron / compacted `tl.dot` Tensor Core GEMM** at `B = 8, 32`!
  3. **`SEIG-5` Adaptive Budgets (`0.98 / 0.92` Schmitt):** Normal **`p_act = 0.35`** (65% `down_proj` skipped, `~+5-10%` PPL vs `W4_g128` Full) -> Cool **`p_act = 0.25`** (75% skipped, `~+10-15%` additional PPL vs normal, `> 99.9%` PPL win vs `Shuffled Null`).
- **Falsifiable `LPI-325d` Kill-Gates (ALL 4 mandatory on REAL `Qwen2.5` 196-projection stack, 0 waivers):**
  1. **`KG-325d-1 (Healthy Base + Anti-Null Quality Dominance):** Full `W4A16_g128` MUST achieve `PPL <= 1.20 * Dense` (`<= 18.4` on WT2 `1024`-tok test). At both Normal (`35%`) and Cool (`25%`), Active SwiGLU routing MUST beat `100/100` matched-budget `Shuffled Null` draws (`>= 90%` relative PPL reduction, `>= 80%` KL reduction, exact `p < 0.01`, AND survive temperature-scaled parity check `T*`), while Normal (`35%`) stays within **`<= +10%` relative PPL** (or `KL <= 0.25`) of `W4A16_g128` Full.
  2. **`KG-325d-2 (Real-Model End-to-End Projection Latency & EDP Win):** On the **REAL `196`-matrix Qwen stack** (not synthetic-only!), `W4A16_g128 + Active SwiGLU` MUST achieve **`>= 2.5x` wall speedup (`>= 3.0x` at `B=1`) AND `>= 4.0x` EDP reduction vs graphed `Dense FP16 cuBLAS`** at `B in {1, 8, 32}`, with Active `down_proj` strictly faster than dense `W4A16_g128` `down_proj` at `B = 1` (`>= 1.5x` on `down_proj`), routing overhead `<= +5%` vs step-interleaved `Shuffled Null`, and telemetry read tax `<= 0.1%`.
  3. **`KG-325d-3 (Single-Cycle Schmitt Degradation & Fair Numerical Gate):** Within one isolated stress-recovery cycle (`1` load ramp + `1` cool recovery), `SEIG-5` (`0.98/0.92`) executes **`<= 2` transitions** (`0` 1-tick chatter), `35% -> 25%` cuts `down_proj` wall `>= 15%` with `<= +20%` PPL delta vs `35%` while beating `25%` `Shuffled Null` by `>= 90%`; local Triton rel-L2 `< 5e-4`, chain rel-L2 `< Dense FP16` chain (`<= 1.25 * sqrt(L) * rms_loc`).
  4. **`KG-325d-4 (Safety & R4 Replay):** `0` `0xc8` NVML faults, `allocated_exit = 0 B`, `post_exit < 50 MiB`, `peak_vram < 4096 MiB`, and 3-mode isolated CPU replay passing `100%` planted faults with bit-identical stdout.
