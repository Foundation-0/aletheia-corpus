# LPI-324b/325b V2 | RTX 3080 Laptop, sm_86
**PARTIAL.** Replaying the stack in one call made MCP faster than both graphed controls at every batch. At batches 8 and 32 it used fewer tiles on every step. Holding the original workload fixed, it missed both larger latency targets and the batch 32 speedup over dense.
The shuffled control was faster at all three batches. This run shows no timing advantage for the chosen routes. Graph capture, fusion, routing precision and kernels changed together. This experiment cannot isolate the contribution of Python launch gaps.

## Preregistered wall targets
Speedups are Dense / MCP and Full / MCP using V2 wall times. Fixed uses the same MCP graph forced to 14 tiles and rank 8. Adaptive beat both speedup thresholds in every batch. Below the lower bound means faster than forecast, outside the exact interval.
|B|Target ms|Required × Dense / Full|Adaptive ms|Adaptive × Dense / Full|Fixed ms|Fixed × Dense / Full|Fixed verdict|
|---:|---:|---:|---:|---:|---:|---:|---|
|1|0.50 to 0.65|>5 / >2.5|0.408624|9.13 / 3.12|0.463761|8.04 / 2.75|Faster than band, both ratios pass|
|8|0.52 to 0.67|>5 / >2.5|0.553990|7.03 / 4.63|0.720021|5.41 / 3.56|Wall fails, both ratios pass|
|32|0.86 to 1.01|>3 / >3|0.899626|3.60 / 4.48|1.261548|2.56 / 3.20|Wall and Dense ratio fail|

## V1 / V2 per step
Each cell shows V1 then V2. All four V2 arms were graphed. V1 used eager launches of cuBLAS or Triton. Values are pooled means over measured steps, rounded only for display.
|B|Policy|Wall ms|Event ms|Board W|J/step|EDP J·s|GB/s|Read us|Tax %|
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
|1|Dense cuBLAS|3.778531 / 3.730828|3.755927 / 3.712030|79.6934 / 62.5772|0.3011239 / 0.2334649|0.001137806 / 0.000871017|284.1691 / 287.8025|0.0000 / 0.0000|0.00000 / 0.00000|
|1|Full Triton|1.711626 / 1.276466|1.692720 / 1.262602|67.4534 / 63.2484|0.1154549 / 0.0807344|0.000197616 / 0.000103055|78.4153 / 105.1479|0.0000 / 0.0000|0.00000 / 0.00000|
|1|Async MCP|3.701751 / 0.408624|3.677903 / 0.395580|48.8296 / 70.4590|0.1807549 / 0.0287913|0.000669110 / 0.000011765|10.1975 / 75.0503|1.2159 / 0.1050|0.03285 / 0.02570|
|1|Shuffled Null|3.208244 / 0.386254|3.190384 / 0.372215|35.4953 / 76.6484|0.1138776 / 0.0296057|0.000365347 / 0.000011435|11.7662 / 71.3128|0.8196 / 0.1594|0.02555 / 0.04128|
|8|Dense cuBLAS|4.003558 / 3.896284|3.968447 / 3.880991|75.6491 / 78.6049|0.3028655 / 0.3062669|0.001212540 / 0.001193303|268.1969 / 275.5810|0.0000 / 0.0000|0.00000 / 0.00000|
|8|Full Triton|1.824396 / 2.566413|1.796703 / 2.551715|79.7862 / 78.1534|0.1455617 / 0.2005738|0.000265562 / 0.000514755|73.5683 / 52.2978|0.0000 / 0.0000|0.00000 / 0.00000|
|8|Async MCP|3.679707 / 0.553990|3.653904 / 0.540523|48.8913 / 78.9452|0.1799056 / 0.0437349|0.000662000 / 0.000024229|10.2586 / 45.4265|1.4345 / 0.1130|0.03898 / 0.02041|
|8|Shuffled Null|3.397851 / 0.550343|3.373925 / 0.535907|49.4758 / 79.8668|0.1681112 / 0.0439541|0.000571217 / 0.000024190|11.1096 / 45.7275|1.2484 / 0.1772|0.03674 / 0.03221|
|32|Dense cuBLAS|3.348573 / 3.235189|3.314026 / 3.219757|75.7319 / 79.3756|0.2535937 / 0.2567951|0.000849177 / 0.000830781|320.6565 / 331.8946|0.0000 / 0.0000|0.00000 / 0.00000|
|32|Full Triton|3.378710 / 4.033756|3.351145 / 4.018115|72.4519 / 79.3043|0.2447939 / 0.3198943|0.000827087 / 0.001290376|39.7246 / 33.2736|0.0000 / 0.0000|0.00000 / 0.00000|
|32|Async MCP|4.490154 / 0.899626|4.460201 / 0.883330|51.8165 / 79.0966|0.2326639 / 0.0711574|0.001044697 / 0.000064015|8.4070 / 27.9736|2.4611 / 0.1191|0.05481 / 0.01324|
|32|Shuffled Null|4.449373 / 0.893015|4.421199 / 0.878989|49.9946 / 79.2566|0.2224447 / 0.0707774|0.000989739 / 0.000063205|8.4841 / 28.1807|1.4531 / 0.1690|0.03266 / 0.01893|

## What was measured
Each step runs 32 distinct synthetic 4096 × 4096 projections with the same weight and residual hashes as V1. Gated and full outputs differ by design. No model quality was tested.
Each batch used four counterbalanced blocks of five 300 ms windows. Dense and Full formed one pair, MCP and Null the other. The fixed diagnostic separated them. Each primary arm occupied each outer position once. V1 used sequential windows.
Each batch had four static CUDA graphs. MCP and Null shared both regime graphs. A pinned command selects phase and route table. Null uses shuffled past telemetry for random masks under the same live budget rule.
One host replay runs one FP32 Hermitian router and two kernels per gated layer, an FP32 U reduction then fused gather, unpack, dot, scale and V update. Batch 1 uses GEMV. Larger batches split FP32 inputs into two FP16 MMA terms. Batch 32 uses four warps and width 128. Timed CUDA allocation growth was zero.
Wall includes safety checks, events, command writes, synchronization and logging. Events bracket replay. Read measures the packed snapshot, decode and graph selection. V1 included freshness in Read. V2 charges shared freshness to wall. Mean policy tax stayed below 0.1% in every arm and batch.
GB/s is logical weight plus residual bytes divided by wall time, weighted by actual regime. Dense, Full, normal and cool use 1073.742, 134.218, 37.749 and 25.166 MB per step. This does not measure DRAM traffic.
NVML board power used six samples per V2 window with trapezoids and constant edges. Lag and averaging can mix adjacent arms. Joules exclude CPU energy and include idle draw. EDP multiplies J/step by wall seconds. Treat small differences cautiously.

## Switching and correctness
SEIG-5 used 80 W and 7.7 GiB normalization, a 72 °C soft trigger and 78 °C pause. The 468 real samples yielded seven controller changes at sequence numbers 133, 140, 164, 183, 199, 230 and 239. Filtered power crossed the decision threshold before 72 °C. Temperature first reached 72 °C at sample 259.
MCP changed graphs three times across measured replays, entering cooldown at 139, returning at 140 and entering again at 164. Exact nanosecond times are in `mcp_changes` and `sensor_changes`. All live telemetry came from hardware.
Cool (10, 4) steps for B = 1, 8, 32 were 1654/2939, 2168/2168, 1335/1335 for MCP and 2522/3110, 2182/2182, 1346/1346 for Null. The unequal batch 1 mix confounds route comparisons.
Offline only, 71 → 72 → 73 → 71 °C produced normal → cool → cool → normal. A separate 30 → 80 → 30 W test also switched twice.
All 480 fused layer outputs across batches, full and both routed regimes passed relative L2 < 0.001 against independent FP32 chains. Worst fused error was 0.000181543 and worst gated error 0.0000410233. The unchanged dense FP16 control reached 0.00202256 and exceeds that bound.
GPU `hermitian_group8_64_rope` with RoPE on scored 16/16 and 64/64 at both 4095 and 1000000, 160/160 (100.00%). FP64 normalized feature drift peaked at 5.55e-17. The separate FP32 router also scored 160/160.

## Safety and receipts
The guarded measurement took 25.265755 s including setup. GPU peaked at 75 °C, PyTorch at 1264.923 MiB allocated and 1344 MiB reserved, NVML at 1579 MiB. No pauses or hardware fault bits. The 60 windows included 21010 steps. Exit allocation was 0 bytes and post-exit nvidia-smi showed 2 MiB.
One tuning attempt failed during buffer setup and still held 1216729600 allocated bytes at its cleanup check (2 MiB after exit). The final worker clears failed frames before auditing cleanup. Pilot data are excluded.
Run `./verify_v2.sh` for CPU replay. The three isolated modes passed with CUDA hidden, identical stdout, empty stderr, zero bare asserts and 19/19 planted faults detected. Replay audits recorded checks and recomputes routing, telemetry and metrics. It does not repeat matrix products.
- Trace SHA-256 `e7403250c940ad88ac42a07d4fabb6f8922cf820e4013249fd84c571a6953bac`
- Replay SHA-256 `cc191071277d8475bafde2105bc802d468fcb68bd2365abd76f42256f985e06a`
