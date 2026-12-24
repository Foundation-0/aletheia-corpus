# LPI-324 | Live sensor selection on the i9-11900H | PARTIAL

## Plain-English intuition
The best clue was how long a short read through the actual operands took. Its median rose from 21 µs at 20 KiB to 323 µs at 40 MiB.
Package watts rose by 14.23 W during CPU pulses. The GPU stayed near idle, and its memory use stayed flat.
The controller identified 63 of 64 working-set tiers. Removing the three timing probes cut that to 16.
For runtime prediction alone, a linear fit to the operand probe beat the full model, 997 versus 1,047 µs RMSE.
The safety guard caught two more relative spikes than determinant selection alone. Nine spikes still went undetected.
Polling cost more than the kernel time saved. Keep the fixed path for jobs this short.

## Host and measurements
The 22.55 s main sweep used 160 randomized windows in balanced blocks of eight, half with a CPU pulse capped near 28 ms.
Idle means no added pulse. Background work continued. Post-panel CPU temperatures ranged from 89 to 96 °C.
The collector checks the package before work and pauses at 98 °C. Peak collector RSS was 287.5 MiB. Hardware access was read-only.
The RTX 3080 Laptop GPU was monitored only. NVML v2 reported 1.06 MiB used at exit, with driver reservations separate. No CUDA, PyTorch or GPU SRAM experiment ran.
The CPU has 48 KiB L1d, 1,280 KiB L2 and 24 MiB LLC. Test footprints were 20 KiB, 640 KiB, 10 MiB and 40 MiB.
Each job processes 4 × 2²¹ outputs from a frozen ternary diagonal plus a rank-eight residual with precomputed Vᵀx.
Active rank is simultaneous width. All paths compute all eight components. Full output checks ran at setup and sampled checks ran per job.
Tile and width pairs (2048,8), (1024,4), (512,2), (32768,8) were selected 13, 39, 9 and 3 times respectively.

## Real host sensor atlas
Read costs are medians over 160 windows. SDs use native units below. Δ is loaded mean minus idle mean. Timing SDs pool all footprints.
Rank uses training prior EIG per µs. A dash marks zero gain. The VRAM rank reflects a safety prior despite zero observed variation.
[Full atlas and scores](replay.json) covers all 75 read operations. The [raw trace](host_sensor_trace.json) retains bundled fields, paths, denied reads and raw-clock nanoseconds.

| Source and units | Read µs | Idle SD | Load SD | Δ | Rank |
|---|---:|---:|---:|---:|---:|
| /sys/class/thermal/thermal_zone7/temp °C | 50.71 | 0.927 | 1.305 | -0.188 | 8 |
| /sys/class/hwmon/hwmon9/temp8_input °C | 13.73 | 4.884 | 4.870 | -0.200 | 2 |
| /sys/class/powercap/intel-rapl-mmio:0/energy_uj pair, W | 112.76 | 8.287 | 8.325 | +14.234 | 21 |
| /proc/pressure/cpu some avg10 % | 16.22 | 0 | 0 | 0 | - |
| /proc/pressure/memory some avg10 % | 10.99 | 0 | 0 | 0 | - |
| /proc/pressure/io some avg10 % | 9.65 | 0.370 | 0.365 | -0.013 | 5 |
| /proc/meminfo MemAvailable MiB | 17.38 | 55.96 | 57.25 | -0.51 | 19 |
| NVML power W | 14.29 | 0.098 | 0.102 | -0.004 | 1 |
| NVML GPU °C | 3.92 | 0.458 | 0.453 | +0.013 | 3 |
| NVML VRAM MiB | 88.48 | 0 | 0 | 0 | 4 |
| NVML SM / memory MHz | 3.19 / 1.50 | 0 | 0 | 0 | - |
| NVML GPU utilization % / throttle mask | 5.30 / 13.14 | 0 | 0 | 0 | - |
| nvidia-smi bundle, power W | 24542.35 | 0.092 | 0.101 | -0.007 | 23 |
| CLOCK_MONOTONIC_RAW operand touch µs | 98.93 | 145.91 | 123.24 | -41.67 | 10 |
| Raw clock pointer chase µs | 148.79 | 71.46 | 71.03 | +1.83 | 14 |
| Raw clock 4 MiB scan µs | 242.84 | 51.84 | 34.84 | -4.06 | 13 |

Four other RAPL counters denied access. Package watts use two MMIO reads across a mean 5.24 ms interval. Only reads are charged.
The seven direct ctypes NVML calls together took 130.89 µs median. The equivalent subprocess cost 188 times as much.

## Selection and evaluation
Windows 1–64 fit standardized ridge sensor loadings, noise and per-tier kernel times. Windows 65–96 calibrate forecasts and alarms. Windows 97–160 are held out.
State axes are package °C and W, GPU W, used VRAM, footprint tier, scan time as a bus-pressure proxy, and fixed-kernel time.
SEIG-5 first minimizes the largest remaining variance over four direct safety axes. Their diagonal block makes this an exact one-step spectral choice.
SchurEig then greedily maximizes ½ log(1 + aᵀΣa/s) per µs. Each scalar update uses u = Σa and Σ ← Σ − uuᵀ/(s + aᵀu), O(p²).
Each window restarts from the training prior. Designs are cached. The controller uses inferred tier and pressure to choose the fastest eligible training median.
High estimated temperature, power or VRAM restricts width to four or less. The replay also checks raw extremes before clipping can hide them.
The 900 µs training-median budget drops to 550 µs on alternate low-risk frames. Random polling shares the exact budget sequence.
The full-panel collector reads every source for comparison. Live choices use only selected readings and execute at randomized positions among all four paths.
RMSE forecasts the same fixed (2048,8) job using a nonnegative affine calibration. The shuffled control permutes whole windows separately within calibration and test.
Spike labels use post-panel temperature >93 °C or panel package power >50.23 W, the calibration 90th percentiles. Predicted alarms use each model's calibration percentiles.
GPU thresholds of 11.555 W and 90% VRAM had no events. These relative spikes do not establish protection against hardware limits.

## Held-out benchmark
Tax is summed recorded read time divided by measured job time. Job plus reads is a replay estimate excluding controller computation, which averaged 316 µs live.
EDP averages package mJ × job ms, including background energy and excluding polling. Three panels had a zero energy delta on one path, leaving 61 matched panels.

| Policy | RMSE µs | Recall | False alarms | Read tax | Job ms | Job + reads ms | EDP mJ·ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| woodbury_mcp + SEIG-5 | 1047 | 20/29 | 10 | 32.0% | 3.247 | 4.288 | 736.4 |
| static_blind | 2397 | 0/29 | 0 | 0% | 3.295 | 3.295 | 771.1 |
| random_poll | 1914 | 4/29 | 3 | 31.1% | 3.319 | 4.351 | 775.5 |
| all_sensors_poll | 1093 | 23/29 | 9 | 1360.9% | 3.254 | 47.541 | 737.1 |
| shuffled_sensor_null | 2448 | 13/29 | 16 | 30.4% | 3.386 | 4.415 | 804.8 |

## Verdict and kill gates
**PARTIAL.** Prediction improved over blind and random. Determinant-only polling skipped package power 11 times and caught 18/29. Guarded polling covered all four axes every time.
**Latency gate failed.** Actual read costs exceeded budget in 44/64 windows. The 48 µs mean kernel saving cannot pay for 1,040 µs of reads.
In a separate [live sparse run](sparse_trace.json), only requested sensors and one chosen path ran per adaptive job. Mean wall time rose from 3.983 to 5.662 ms, winning 3/32 randomized pairs.
That run included controller and energy read time, excluding shared waits and thermal prechecks. Tier accuracy was 29/32. Its thermal conditions differed from the main sweep.
Paired 95% bootstrap intervals over eight balanced blocks include zero for both kernel time (−165 to +42 µs) and EDP (−98 to +10 mJ·ms).
**Null gate passed.** The shuffled control lost on RMSE and job plus reads. None of 100 further held-out permutations beat blind RMSE with calibration frozen.
**Fault checks passed.** Offline injections covered 10,000× noise understatement, collinear zero noise, stuck values, stale times, batch mismatch, false null wins and GPU/thermal extremes.
In the T4c toy trap, pure determinant left worst variance 9 and estimated zero heat. SEIG-5 left 1 and estimated 4.5 for a planted 5. Maximum real batch disagreement was 1.5e−15.
**R4 passed.** Run `bash verify.sh` for offline replay only. Both traces passed `-I -B`, `-I -O -B` and `-I -B -W error` with identical bytes per script and no bare asserts.
Main trace SHA-256 `203b21bbe038d5aba2dfb600501c919a45c472e23b3e2fade5ef69c7ba2818c4`
Main stdout SHA-256 `de372759eac94023528f2003ade1ecacf68e7e0c8802def90c0a93006636397d`
