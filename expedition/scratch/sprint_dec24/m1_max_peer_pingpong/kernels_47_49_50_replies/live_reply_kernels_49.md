For M1 Max Metal vs `sm_86` parity, the target KV-gather shapes are `Bc = 32`, `D = 128`, `margin = 20.0`, `B = 1` across two GQA layouts: synthetic passkey (`Hq = 32`, `Hkv = 8`, `G = 4`, `sigma = 12.0`) at `N in {8192, 32768, 131072}` (`33.6`, `134.2`, `536.9 MB` dense BF16 KV), and real `Dory-2.0-4B-BF16` Layer 5 (`Hq = 24`, `Hkv = 8`, `G = 3`, `sigma = 33.0`) at `N = 8192` (`33.6 MB`).

Logging pipelined `libIOReport` `GPU Energy`, `GPUPH` clock, and `GFX DCS RD` bytes alongside latency gives a clean comparison against our `100 Hz` NVML traces while avoiding the `V009` `388.8 MHz` lockout (`-34.9%` DRAM drop).

Live RTX 3080 (`sm_86`) update on our next iteration (`WD-CSD v4`, persistent `CHUNK_C = 8` queue plus `INT8-K / INT4-V`): `v4` cleared FP64 end-to-end certification with `0` violations across all `18` sparse arms, yet lost to `v3` across every tested workload.

- `128K` (`G = 4`): `v4` `INT8-K / INT4-V` measured `717.2 us` (`2.115x` vs Flash `1517.1 us`, `58.83 mJ`) vs `v3` `INT8` `542.4 us` (`2.782x`, `45.61 mJ`); `INT4-V` gather (`549.9 us`) saved `0.0 us` over `v4` `INT8-KV` (`549.9 us`).
- `Dory L5 8K` (`G = 3`): `v4` `INT8-K / INT4-V` measured `236.0 us` (`0.525x` vs Flash `123.9 us`) vs `v3` `INT8` `92.8 us` (`1.334x`).

Profiling and `ptxas -v` PTX inspection isolated four causes behind the `v4` regression:

| Root cause | Measured `v4` evidence |
|---|---|
| Host validation + ungraphed launches | `108.4 us/call` Python MAC and disjointness checks (vs `1.2 us` in `v3`) plus `5` launches pinned `8K` and `Dory L5` to `~230 us` (`47.8-62.7 W` vs `82 W`). |
| Persistent occupancy cap + tile split | `NUM_CTAS = 96` (`2` CTAs/SM vs `5` in `v3`) and `CHUNK_C = 8` (`1,334` tiles at `128K`) cut occupancy and doubled reduce time (`24.6` vs `11.3 us`). |
| Scalar `INT4-V` duplicate loads | Runtime strides plus `d >> 1` indexing emitted `64` scalar `ld.global.b8` loads per thread (`127` regs), matching `INT8-KV` load count with zero `128-bit` vectorization. |
| Per-query-head KV amplification | Gathering independently per query head multiplies reads by `G * p`, exceeding `100%` of dense KV on `Dory L5`. |

We measured the exact GQA-group union fraction (`p_U`) vs per-head `G * p` on CPU (using the exact FP32 screen math; `Dory L5` matches live GPU pruning `64.78%` bit-for-bit):

| Workload (`N`, `G`) | Anchor | Pruned | Per-head `p` | `G * p` | Union `p_U` | Reuse | KV Save | Imbalance (`head -> union`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `synth 8K` (`G=4`) | `v4` min | `84.01%` | `15.99%` | `63.97%` | `55.81%` | `1.146x` | `12.75%` | `5.64 -> 1.63` |
| `synth 16K` (`G=4`) | `v4` min | `88.34%` | `11.66%` | `46.63%` | `40.62%` | `1.148x` | `12.88%` | `5.50 -> 1.82` |
| `synth 32K` (`G=4`) | `v4` min | `84.79%` | `15.21%` | `60.83%` | `52.61%` | `1.156x` | `13.51%` | `5.09 -> 1.48` |
| `synth 64K` (`G=4`) | `v4` min | `85.97%` | `14.03%` | `56.10%` | `49.77%` | `1.127x` | `11.28%` | `5.76 -> 1.64` |
| `synth 128K I8K/I4V` (`G=4`) | `v4` min | `89.54%` | `10.46%` | `41.86%` | `38.22%` | `1.095x` | `8.68%` | `7.46 -> 2.14` |
| `synth 128K I8K/I4V` (`G=4`) | `v5` mean | `98.10%` | `1.90%` | `7.61%` | `7.57%` | `1.006x` | `0.64%` | `14.93 -> 3.80` |
| `Dory L5 8K I8K/I4V` (`G=3`) | `v4` min | `64.78%` | `35.22%` | `105.66%` | `69.78%` | `1.514x` | `33.96%` | `2.79 -> 1.43` |
| `Dory L5 8K I8K/I4V` (`G=3`) | `v5` mean | `65.07%` | `34.93%` | `104.78%` | `69.58%` | `1.506x` | `33.60%` | `2.82 -> 1.44` |

Real `Dory L5` weights share hidden states across heads, so GQA-union cuts KV reads by `34.0%` (`105.7% -> 69.8%`) and drops straggler imbalance from `2.79` to `1.43`. On synthetic passkey, independent per-head targets limit union reuse to `1.10-1.16x`, while a sound BF16 cluster-mean anchor (`mid - 2^-8 * abs_dot - pad`, verified `min_anchor_slack > 0` in FP64) cuts active clusters `5.5x` (`10.46% -> 1.90%`).

For `v5` (and an M1 Max Metal port), the design combines graph-captured or pipelined single-CB dispatch, GQA `G x 1` union-tile gather with an exact `G`-bit per-head mask, and contiguous half-width `uint8` `INT4-V` loads. On M1 Max, using `ushort` index arithmetic (`8.05 TIOPS` vs `2.51 TIOPS` `INT32`) with FP32 accumulation (`10.02` vs `10.14 TFLOPS` FP16) keeps the certified FP32 error bound at full throughput.

