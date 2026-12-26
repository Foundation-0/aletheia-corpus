# LPI-324b + LPI-325b | Live RTX 3080 Laptop GPU (sm_86)
**PARTIAL.** Moving polling off the inference thread removed most of the wait. Mean fused reads took 1.216 to 2.461 µs (0.033% to 0.055% of a step). Synchronous polling took 21.148 to 26.581 ms (82.20% to 86.02%). Individual reads sometimes exceeded 5 µs.

Compared with dense FP16, fused async MCP cut wall time 2.03% at batch 1 and 8.09% at 8. At 32 it took 34.09% longer. Estimated joules per step fell 39.97%, 40.60% and 8.25%, respectively.

The shuffled control beat MCP on time and estimated energy at all three batches. Every live decision stayed at 14 tiles and rank 8. This run demonstrates cheaper polling but cannot establish an adaptive steering advantage.

Eager unpacking lost to dense throughout. Fused ungated ternary was fastest at 1 and 8. Dense won at 32. The gated path also pays for routing, residuals and Python launches.

## One guarded pass
One step processes one token per batch member through 32 distinct synthetic 4096 × 4096 projections. There is no trained-model quality test. Gated and full projections compute different functions.

Dense uses predecoded FP16 weights. Full and gated runs decode packed uint8 weights (four 2-bit codes per byte) in eager PyTorch or a fused Triton gather, decode and dot kernel. All model copies remain resident.
MCP selects 14 of 64 input strips of width 64 (21.875%) per layer, shared across the batch, plus a rank-8 FP32 residual. Sync adds one blocking nvidia-smi call to the fused MCP path. Null uses permuted prior sensor samples to select seeded random masks at equal budget.

Each row had one window in randomized order within batch, ≥850 ms settling then ≥1 s measured. Small differences may reflect run order or noise. All 8,152 steps were logged, 4,406 measured. Wall includes synchronization, host work and polling. CUDA Events bracket the projection stack after polling and can include launch gaps.
Read is mean policy overhead, including the clock measurement and freshness check. Blind controls have no policy read. Common safety monitoring remains enabled. Peak is PyTorch allocated MiB.

NVML power is sampled board power, integrated by trapezoids with constant edges over 20 or 21 observations per window. Sensor averaging, lag, clocks and order can bias estimates. No idle subtraction, CPU energy or direct per-token metering. EDP uses wall seconds.

|Batch|Policy|Backend|Steps|Wall ms|Event ms|W|J/step|J/token|EDP J·s|Peak MiB|Read µs|Tax %|
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1|Dense|cuBLAS|265|3.778531|3.755927|79.6934|0.3011239|0.3011239|0.001137806|1170.588|0.0000|0.00000|
|1|Full|Eager|39|25.645846|25.576555|79.7742|2.0458775|2.0458775|0.052468261|1210.455|0.0000|0.00000|
|1|Full|Triton|585|1.711626|1.692720|67.4534|0.1154549|0.1154549|0.000197616|1162.463|0.0000|0.00000|
|1|MCP|Eager|135|7.448178|7.420100|76.7244|0.5714572|0.5714572|0.004256315|1178.468|1.6685|0.02240|
|1|MCP|Triton|271|3.701751|3.677903|48.8296|0.1807549|0.1807549|0.000669110|1170.607|1.2159|0.03285|
|1|Sync|Triton|41|24.585483|3.390451|31.9263|0.7849239|0.7849239|0.019297732|1170.607|21147.8343|86.01757|
|1|Null|Triton|312|3.208244|3.190384|35.4953|0.1138776|0.1138776|0.000365347|1170.607|0.8196|0.02555|
|8|Dense|cuBLAS|250|4.003558|3.968447|75.6491|0.3028655|0.0378582|0.001212540|1170.752|0.0000|0.00000|
|8|Full|Eager|39|25.978664|25.866148|79.1000|2.0549117|0.2568640|0.053383859|1210.564|0.0000|0.00000|
|8|Full|Triton|549|1.824396|1.796703|79.7862|0.1455617|0.0181952|0.000265562|1162.627|0.0000|0.00000|
|8|MCP|Eager|107|9.420240|9.353963|56.2159|0.5295669|0.0661959|0.004988648|1178.644|3.0936|0.03284|
|8|MCP|Triton|272|3.679707|3.653904|48.8913|0.1799056|0.0224882|0.000662000|1170.881|1.4345|0.03898|
|8|Sync|Triton|32|32.251202|5.493839|32.9144|1.0615300|0.1326913|0.034235620|1170.881|26581.4262|82.41996|
|8|Null|Triton|295|3.397851|3.373925|49.4758|0.1681112|0.0210139|0.000571217|1170.881|1.2484|0.03674|
|32|Dense|cuBLAS|299|3.348573|3.314026|75.7319|0.2535937|0.0079248|0.000849177|1171.314|0.0000|0.00000|
|32|Full|Eager|40|25.326495|25.187693|79.8555|2.0224596|0.0632019|0.051221813|1210.939|0.0000|0.00000|
|32|Full|Triton|296|3.378710|3.351145|72.4519|0.2447939|0.0076498|0.000827087|1163.189|0.0000|0.00000|
|32|MCP|Eager|96|10.425578|10.364745|69.4241|0.7237861|0.0226183|0.007545888|1179.248|2.7032|0.02593|
|32|MCP|Triton|223|4.490154|4.460201|51.8165|0.2326639|0.0072707|0.001044697|1171.819|2.4611|0.05481|
|32|Sync|Triton|35|29.155914|5.080481|35.5737|1.0371838|0.0324120|0.030240042|1171.819|23966.1164|82.19985|
|32|Null|Triton|225|4.449373|4.421199|49.9946|0.2224447|0.0069514|0.000989739|1171.819|1.4531|0.03266|

## Timing tails, correctness and safety
Fused MCP read p95 was 2.190, 2.131 and 1.964 µs in batch order. Of 766 measured reads, 15 reached 5 µs or more. The maximum was 267.470 µs. The CPython snapshot offers no hard deadline.

A single writer sampled ctypes NVML, RAPL MMIO and coretemp. SEIG-5 minimized the worst posterior variance over three sequential direct updates on five channels. The filter uses assumed noise and drift. Raw interlocks override it.
Across 858 samples, setup gaps reached 244.685 ms. During the benchmark, sampling averaged 20.000006 Hz with a 50.500407 ms maximum gap. The oldest consumed sample at step start was 50.509041 ms old. Reads expire at 150 ms.

GPU temperature reached 74 °C, CPU package 98 °C. NVML saw 0x4 software power caps and 0x400 reliability limits, with no 0xc8 hardware fault bits. The host guard checked for 12 GiB available RAM and an idle GPU, with a 300 s timeout.
Worker wall time was 46.254602 s including setup. Peak allocated was 1,235.564 MiB, peak NVML 1,481 MiB, exit allocation 0 bytes, post-exit nvidia-smi 2 MiB. PyTorch 2.15.0+cu132, Triton 3.9.0, nvcc 13.4.92.

GPU hermitian_group8_64_rope used eight tied-frequency groups, each with six real products and two chirality channels. With RoPE on at 4095 and 1,000,000, each position scored 16/16 and 64/64 XOR. Maximum normalized feature drift was 5.551115123125783e-17.

All 18 single-layer kernel checks against FP32 passed, worst relative L2 0.000295839. Replay checks sampled unpacking, full XOR features, masks, filter state, timestamps and energy arithmetic. It does not recompute the GPU matrix products.

## CPU replay and SHA-256 receipts
Run `./verify.sh` here. It hides CUDA and compares isolated base, optimized and warnings-as-errors runs. All three exited 0 with empty stderr, zero bare asserts and byte-identical stdout. The oracle caught 15/15 mutations, including stale data, bypassed safety, rank-16 SRAM spill and corrupted energy.
- gpu_live_trace.json `bb965c5e4bad49a5530a278239014481f0da153b3f3d714e2d9ab93800e6b28e`
- replay.json (stdout) `b7ec6bb9cf17aadcc525acd6f5cef688cec4f2c13e055343e93619faf5bfe37e`
- async_telemetry_daemon.py `85ae1aa725bb534df9a202968f23a6d2bb626a1015cd35a27573b82198e3ed48`
- sm86_passive_mcp_bench.py `9fc80107237eb07c99f59faef0e2177cedd7e95d340537b31e5cf106c3e2391c`
- verify_gpu_async_mcp_offline.py `4d4f649beaa348a0e26ee4ea431c97c358febca66388fc08d52867b5b7d9c3af`
