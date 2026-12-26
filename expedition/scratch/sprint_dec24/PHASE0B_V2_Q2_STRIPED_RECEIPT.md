# Phase 0B v2 · Qwen2.5-1.5B · RTX 3080 Laptop · 24 December 2026

**KILL** · $0.00 cloud · numeric PASS · quality KILL · speed KILL

## B=1 gates · required ≥1.35× throughput and ≥1.25× tok/J vs W4
- **PROJECTION** fused Q2 vs W4 reached 1.084464× throughput and 1.056784× tok/J.
- **E2E** fused Q2 vs W4 reached 1.077298× throughput and 1.001635× tok/J.

## 28-layer CUDA graphs · ms / effective GB/s / tok/s / J per token

|Scope|B|V5 W4A16 g128|Q2 striped|Q2 striped + G3|Q2/W4 speed / tok/J|G3/W4 speed / tok/J|
|---|---:|---:|---:|---:|---:|---:|
|projection|1|3.869926 / 174.569 / 258.403 / 0.32826538|3.741258 / 93.022 / 267.290 / 0.31273134|3.568514 / 97.525 / 280.229 / 0.31062676|1.03439 / 1.04967|1.08446 / 1.05678|
|projection|4|4.868397 / 138.766 / 821.626 / 0.11479447|4.222521 / 82.420 / 947.301 / 0.09338021|4.019939 / 86.574 / 995.040 / 0.09068948|1.15296 / 1.22932|1.21106 / 1.26580|
|projection|8|5.027442 / 134.376 / 1591.266 / 0.05206687|4.930119 / 70.591 / 1622.679 / 0.05438235|4.729056 / 73.592 / 1691.670 / 0.05243986|1.01974 / 0.95742|1.06310 / 0.99289|
|projection|32|6.395203 / 105.637 / 5003.751 / 0.01803926|10.159386 / 34.256 / 3149.797 / 0.02669313|9.913883 / 35.104 / 3227.797 / 0.02546424|0.62949 / 0.67580|0.64508 / 0.70842|
|e2e|1|6.135811 / 186.172 / 162.978 / 0.52054268|5.902759 / 138.032 / 169.412 / 0.51597674|5.695556 / 143.053 / 175.575 / 0.51969318|1.03948 / 1.00885|1.07730 / 1.00163|
|e2e|4|7.309676 / 156.275 / 547.220 / 0.15924286|6.701946 / 121.572 / 596.842 / 0.14123191|6.467167 / 125.985 / 618.509 / 0.13464263|1.09068 / 1.12753|1.13027 / 1.18271|
|e2e|8|7.752665 / 147.345 / 1031.903 / 0.09280682|7.742382 / 105.235 / 1033.274 / 0.08813542|7.509014 / 108.505 / 1065.386 / 0.07886857|1.00133 / 1.05300|1.03245 / 1.17673|
|e2e|32|11.112421 / 102.796 / 2879.660 / 0.02893342|15.312708 / 53.209 / 2089.768 / 0.04419301|15.044934 / 54.156 / 2126.962 / 0.04136305|0.72570 / 0.65471|0.73862 / 0.69950|

The speed arms use all 28 layers at the indicated weight precision. V5 uses striped GEMV at B=1 and its original batched path otherwise. Projection includes both norms and SwiGLU on shared real taps. E2E replays position 256 with per-lane validation KV, grouped attention and tied FP16 E₀ logits.
GB/s counts packed body weights and scales once (W4 675,569,664 B, Q2 348,020,736 B), plus 466,747,392 B for E₀ in E2E. This is logical bandwidth. Throughput uses batch size divided by median synchronized replay time.

Fused Q2 was fastest relative to W4 at B=4. At B=32 its E2E throughput fell to 73.86% of W4. The B=1 results do not support advancing this kernel to the edge/L40S arm.

## Numeric and kernel checks
- CPU and GPU unpack matched all 4,096 lanes bitwise, max error 0.0. Worst relative L2 across 448 Q2 projections was 0.0002830723824 vs FP32 accumulation of FP16 weights.
- Worst relative L2 vs unfused H₁₂₈ was 5.174965918e-05 for RMSNorm, 3.438010754e-05 for SwiGLU and 2.702297752e-05 for attention output. Attention alone vs SDPA reached 0.0002170297666. All < 0.001.
- BN=128 spans 32 B for Q2 and 64 B for W4. Two warps unpack Q2 with FP16 bitcast((c << 1) | 0x6400) − 1027. GEMV uses BK=8 and 49–64 registers/thread with zero reported spills. Batched BK=32 uses tensor cores.
- G6 split K for QKV/O/GateUp/Down is 12/16/12/32 at B=1 and 6/8/12/16 otherwise. CTA counts divide evenly into 48-SM waves. The last CTA reduces FP32 partials in the same launch.
- E2E G3 folds all 112 rotations into 56 norms, 28 SwiGLUs and 28 attention outputs. Projection-only uses 28 separate O-input butterflies. At B=32 E2E avoids 48.63 MB of logical intermediate reads/writes. Physical HBM savings were not measured.

## T1 vs fixed-order H₁₂₈ GPTQ · Δ = T1 − fixed

|W4 layers|Corpus|Fixed PPL|T1 PPL|Δ PPL|Δ %|Wins / 600|Raw p|Holm p|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|0,21,22|WT2|39.7226468042|42.0195878451|+2.2969410408|+5.78245|186|6.438586306e-21|2.575434522e-20|
|0,21,22|C4|47.3221946789|46.6344556987|-0.6877389802|-1.45331|327|0.03040108794|0.03977682491|
|0,6,10,21,22|WT2|35.5314301843|36.7760003917|+1.2445702074|+3.50273|234|7.921109508e-08|2.376332853e-07|
|0,6,10,21,22|C4|40.5706327304|39.6034121519|-0.9672205785|-2.38404|329|0.01988841245|0.03977682491|

T1 raised WT2 PPL significantly at both budgets. Neither C4 improvement met Holm p < 0.01. Two-sided paired sign tests use chunk mean NLL, zero ties, one family of four. WT2 test uses 600 consecutive 256-target windows, which may be correlated. C4 uses the first 600 eligible validation documents, 256 targets each.
Matched 2,048 WT2 training inputs, 1% damping and FP16 folded evaluation. All 196 W4 and standard Q2 code/scale pairs matched Phase 0. T1 sorts by descending panel trace then diagonal, equilibrates before reverse Cholesky and restores natural codes and scales offline.
T1 adds zero decode operations (0.0 ns by construction). Four alternating B=1 E2E rounds measured the following wall times. Timing cannot establish exact nanosecond equality.
- k=3 fixed 5.7503112 ms, T1 5.7488843 ms, T1/fixed 0.9997519×.
- k=5 fixed 5.7959657 ms, T1 5.7825585 ms, T1/fixed 0.9976868×.

## Integrity and SHA-256

Local guarded runs used 12 GiB minimum available RAM, idle GPU and a 600 s cap each. The missing scripts/host_resource_guard.py path was linked to the hash-matched Phase-0 guard. Seed 2400. No cloud jobs.
Quality 221.101 s, speed 155.296 s. Both exited at 0 B allocated, 0 NVML and journal Xids. Peak 76 °C. 24 slowdown samples outside accepted windows, zero inside. 88 accepted windows, 0 rejected.
Three cyclic rounds per main comparison, ≥0.4 s warm-up and ≥1 s measured per window. J/token uses median ΔnvmlDeviceGetTotalEnergyConsumption / tokens, converted from mJ. Counter-derived B=1 power varied about 80–96 W, so small efficiency differences are inconclusive.
R4 PASS · -I -B, -I -O -B, -I -B -W error byte-identical · zero bare asserts · 52 planted faults caught per mode (16 unpack, 4 projection, 4 fusion, 7 T1, 21 evidence).
[Package and replay](phase0b_v2_q2_striped/README.md) · [Full precision](phase0b_v2_q2_striped/cpu.json) · [Manifest](phase0b_v2_q2_striped/SHA256SUMS)

```text
a3e623a9f25a2a3022f86483482a547d500eaf49094739085223779521d0d608  quality.json
737790bae6016661f59a600bd27ac76bf9c98ecf14e0cb05fe75b694ae8bb6b9  speed.json
a2398030527706c5030d5a7e27cf31b596c686c4c111087c54eedd2dba5a33d2  banks.pt
0d08a5397a232be661a9640ab310cc0a8081abff5746150349378da56d2e2974  cpu.json
c328eae2c19f37bbd21ff8a4fa753292f0818bbaf7019d790149173582758348  kernels.py
f9819f57a38bb93a59e2fd4d49250fe2494d946070393c0f785611c1450884b7  ptq.py
8ea7f64eafca6395987db59f9587bc26fe52826866363a07b6bcf035d999884b  SHA256SUMS
```
