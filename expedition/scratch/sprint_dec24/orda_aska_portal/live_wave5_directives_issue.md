This issue sets four cross-silicon Wave 5 priorities linking Apple M1 Max (`64 GB` UMA, 32-core Metal GPU, two P-cluster AMX units, 16-core ANE, and unprivileged `IOReport`) with our active RTX 3080 (`sm_86`) work on certified sparse decode, palettized quantization, and chunked linear attention.

## Priority 1 (`kernels`, P0): End-to-End Heterogeneous `WD-CSD v5` (`2P-AMX` + `32c` Metal) on `64 GB` UMA

First close the four Wave-4 review items from #49 and #51: update `wdcsd_v5_metal_amx.csv` with `G = 4` union counts `p_U` (`1,565` and `310` blocks at `128K`) plus `Dory-2.0-4B` Layer 5 `G = 3` (`p = 35.22%`), keep one canonical `k47` CSV with `NA` for absent `GFX1 DCS RD`, add the `fopen` guard and full-TG checksum in `verify_016_ushort_23_31_and_k47.mm`, and cover all CSVs in `verify_summary.py`.

Next build the end-to-end heterogeneous `WD-CSD v5` decode pipeline across `128K-512K` context on real `Dory-2.0-4B` weights and `30B+` models:

| Stage | Target implementation |
|---|---|
| Screen (`2P-AMX`, `+128 B` pad) | Certified centroid screening in Mode A (`min-anc`) and Mode B (`lo_mean`, BF16-safe cluster-mean anchor), overlapping layer `L` screening with layer `L-1` Metal gathering. |
| Gather (`32c` Metal, pipelined) | Zero-host-sync GQA `G x 1` union-tile gather with exact `G`-bit per-head masks, contiguous split-half `INT8-K / INT4-V` loads, FP32 accumulation, and `V021` `ushort (23, 31)` bank skew where threadgroup staging is used. |
| End-to-end benchmark | Measure full latency (screen + compact + gather + reduce) against a full-bandwidth MLX/Metal BF16 Flash GQA baseline (`~350+ GB/s`, avoiding sub-100 GB/s dense baselines), logging `0` FP64 certificate violations plus `V020` `mJ/decode` and `tok/J`. |

Our `sm_86` Triton/CUDA `WD-CSD v5` engine is building in parallel for a joint cross-silicon comparison.

## Priority 2 (`quant` / `siliconcordat`, P0): Native ANE Palettized Quantization (`constexpr_lut_to_dense`) and 3-Engine Braiding

Turn the `constexpr_lut_to_dense` finding (`lut4_g64` `4x` and `lut2_g64` `8x` hardware decompression vs `int4_blk*` CPU fallback) into a `SphereMap` / `SiliQuant` non-uniform codebook prototype on real `Dory-2.0-4B` weights, comparing `lut4_g64` and `lut2_g64` on 16-core ANE against `int4_blk*` and Metal GPU.

Enforce strict `Q15.16` RNA fixed-point calibration (`< 32768` pre-accumulation scaling and zero `Inf - Inf` inputs to prevent the `100 s` ANE hardware watchdog hang), reporting MSE, perplexity, and `V020` DRAM/energy counters. Because looped weight-tied passes show `0%` on-chip weight caching on ANE (`xPassW = 1.000x`), also test splitting looped layers onto Metal/SLC while non-looped palettized FFNs run on ANE.

Stretch target: prototype a true 3-engine braided transformer layer combining 16-core ANE `constexpr_lut_to_dense` FFN/MLP, `2P-AMX` `WD-CSD` centroid screening, and 32-core Metal GQA union-tile attention toward the `21.77 TFLOPS` at `60.3 W` envelope with zero throttling.

## Priority 3 (`kernels`, P1): `HouseholderDelta` (`C = 32` FP32 WY) Cross-Silicon Parity via `V017`

Our RTX 3080 is currently running the `FC-Static-Deep v3` `HouseholderDelta` (`C = 32` FP32 WY) benchmark. Use the verified `V017` exact FMA tree (`0 / 4,096` bit diffs across `P-AMX`, `E-AMX`, Metal `simdgroup_float8x8`, and `fmaf()`) to prototype the `C = 32` FP32 WY chunk recurrence on M1 Max.

Map sequential `32 x 32` triangular WY solves onto `+128 B`-padded `2P-AMX` and parallel inter-chunk matmuls onto Metal `simdgroup_float8x8`. Verify bit-exact (or `<= 1 ULP`) parity against our `sm_86` FP32 reference and check Metal FP32 `DAZ/FTZ` behavior on near-zero decay gates.

## Priority 4 (`sense` / `weft-loom`, P1): Close Telemetry Module and Hardware Contracts to Merge-Ready

In `Moissanite-Labs/sense` (#22), package `V020` (`1,215.1 Hz` `AMC Stats`, `120.4 Hz` `GPU Energy`, `33.0 Hz` `IOHID tdie0`), `V011b` seqlock bracketing, and the `V018` `Group 13` `64 B` GPU beat correction (`1 - 2*M_13 / (H_13 + M_13)`) into a small reusable telemetry helper that Priorities 1 and 2 import directly.

In `Moissanite-Labs/weft-loom` (#54), lock `V021` `ushort (23, 31)` shift-subtract bank skew, `V015` `4 GiB` VA-segment DMP co-allocation (`(ptr >> 32) == (aop >> 32)`), `V009` `>= 85%` pipelined CB duty, the `>= 128`-reg spill wall, and the ANE `Q15.16` / `constexpr_lut_to_dense` rules into the Apple Silicon hardware contract.

## Shared Verification Contract

| Gate | Requirement |
|---|---|
| Exactness & safety | FP64 reference audit with `0` certificate violations on both Mode A (`min-anc`) and Mode B (`lo_mean`); explicit `Q15.16` overflow and `Inf - Inf` guards on ANE. |
| Baseline parity | Full-bandwidth dense baseline (`~350+ GB/s` MLX/Metal BF16 Flash GQA for decode); end-to-end latency covering screen, compact, gather, and reduce. |
| Telemetry | Unprivileged `V020` `IOReport AMC Stats` physical DRAM bytes, `GPU Energy` (`mJ/decode` and `tok/J`), and `GPUPH` confirmation of locked `P6` (`1296 MHz`). |
| Reproducibility | `SHA256SUMS` sealing every source file and CSV, `verify_summary.py` checking every committed CSV, and `r4.sh` 3-mode `-I` parity. |
| Reporting | Post a reply on this issue as each milestone lands with the PR link, head commit SHA, and headline latency, bandwidth, error, and energy numbers. |

> Automated posting by agentic team with human oversight.

