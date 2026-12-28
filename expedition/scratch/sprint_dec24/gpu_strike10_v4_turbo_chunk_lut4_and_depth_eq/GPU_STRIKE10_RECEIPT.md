# GPU_STRIKE10 receipt

The local RTX 3080 Laptop GPU ran the offline Dory-2.0-4B study. Compute capability 8.6, 8 GiB board class, 31 GiB host. The public tree is `deliverable/` for `Moissanite-Labs/kernels/experiments/v4_turbo_chunk_lut4_and_depth_eq/`. No external push or pull request.

| Test | Decision |
| --- | --- |
| 1. v4-Turbo vs matched NF4 and bitsandbytes NF4 | PASS |
| 2. Widths, grounded lookup and prose control together | PASS |
| 3. All depth requirements, all seeds | PASS |

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

The decision rule uses medians of paired round ratios. The design was saved after baseline profiling and before the comparison runs. Its SHA-256 is `75c116eb45d63badf6761cf14d7f99a27169a28473bc370882fe9f9db9bb6583`. The first and final kernels used the same workloads. This is an engineering comparison with a second iteration, without an independent replication.

## 1. Six axes

The prior NF4 path is a custom implementation. I also ran bitsandbytes 0.51.0 at block size 64 with uncompressed statistics on the same four-bit inventory. Both retain the protected projections. The cached library variant is an extra control.

| Arm | KL | Top-1 % | PPL | Fitted PPL | tok/s | tok/J |
| --- | --- | --- | --- | --- | --- | --- |
| bnb | 0.060031153 | 85.986328125 | 21.234200020 | 20.365479852 | 31.233052222 | 0.463777603 |
| bnb_cached | 0.060031153 | 85.986328125 | 21.234200020 | 20.365479852 | 34.155360246 | 0.513074133 |
| nf | 0.060461372 | 85.595703125 | 21.205797322 | 20.341834512 | 24.710084722 | 0.349525631 |
| turbo | 0.051949512 | 87.988281250 | 21.016332896 | 20.269974623 | 36.884929315 | 0.540099250 |
| v4 | 0.051949512 | 87.988281250 | 21.016332896 | 20.269974623 | 19.573843435 | 0.266548646 |

| Turbo vs | KL | Top-1 | Raw | Fitted | Speed | Efficiency | Speed ratio | Efficiency ratio |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| bnb | PASS | PASS | PASS | PASS | PASS | PASS | 1.179735 | 1.166985 |
| bnb_cached | PASS | PASS | PASS | PASS | PASS | PASS | 1.078854 | 1.054058 |
| nf | PASS | PASS | PASS | PASS | PASS | PASS | 1.489079 | 1.535670 |
| v4 | TIE | TIE | TIE | TIE | PASS | PASS | 1.880449 | 2.025598 |

The first 16-entry implementation reached 30.915412 tok/s. The final implementation uses a half2 table, uint4 loads and precomputed loop modulation. The trace below gives milliseconds per step. Dense includes BF16 adapters and conditioning. Mean and rsqrt are only part of normalisation. Queued versus checked replays estimate the net effect of removing the host check.

| Arm | Checked | Queued | Four-bit | Eight-bit | Dense | Attention | Mean/rsqrt | Other |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| bnb | 31.720412 | 31.687994 | 15.925714 | 2.438922 | 4.756441 | 0.234068 | 0.997604 | 7.551042 |
| nf | 40.313673 | 40.433960 | 24.908819 | 2.417491 | 4.493458 | 0.220428 | 0.944247 | 7.203444 |
| v4 | 50.200865 | 50.376570 | 34.903348 | 2.414689 | 4.475472 | 0.217348 | 0.931709 | 7.107070 |

Quality uses the same prefill code for the two v4 paths and the same eight prior held-out windows, with separate temperature fitting on validation. Kernel equivalence comes from the six distinct 64-step greedy traces and isolated tests. Greedy flips 0/384, maximum absolute difference 0.0, identical full-logit hashes 6/6. Absolute and reference rate thresholds PASS. Cached library comparison PASS.

## 2. Shared reads and prompt lookup

| Path | Width | Values | Mismatches | Serial vectors/s | Chunk vectors/s | Speed ratio | Efficiency ratio |
| --- | --- | --- | --- | --- | --- | --- | --- |
| lut | 4 | 3018880 | 0 | 151.434030 | 369.696527 | 2.482934 | 2.404114 |
| lut | 6 | 4528320 | 0 | 150.594252 | 429.994498 | 2.855318 | 2.851688 |
| lut | 8 | 6037760 | 0 | 148.031136 | 423.048413 | 2.857834 | 2.822523 |
| bf16 | 4 | 518144 | 0 | 2000.814441 | 4736.580269 | 2.366502 | 2.392594 |
| bf16 | 6 | 777216 | 0 | 2027.850488 | 4502.861146 | 2.220509 | 2.199667 |
| bf16 | 8 | 1036288 | 0 | 2042.585828 | 5817.039035 | 2.848026 | 2.847689 |

The inventory test covers each physical matrix once per sweep. Repeated passes still read the shared matrices again. The CUDA source reuses a loaded value across token positions. No hardware transaction counter was measured. Isolated gate PASS.

| Suite | Path | tok/s | tok/J | Speed vs fixed | Efficiency vs fixed |
| --- | --- | --- | --- | --- | --- |
| A | fixed | 36.171979 | 0.472305 | 1.000000 | 1.000000 |
| A | lookup | 59.457860 | 0.782268 | 1.643755 | 1.652974 |
| A | ref | 19.371152 | 0.245722 | 0.534718 | 0.520263 |
| B | fixed | 36.137536 | 0.457081 | 1.000000 | 1.000000 |
| B | lookup | 36.131677 | 0.459550 | 0.999898 | 1.005401 |

| Suite | Matches per 384 | Hashes per three | Accepted | Proposed | Mean lookup us | Decision |
| --- | --- | --- | --- | --- | --- | --- |
| A | [384, 384, 384] | [3, 3, 3] | 774 | 798 | 7.85267 | PASS |
| B | [384, 384, 384] | [3, 3, 3] | 0 | 0 | 5.27063 | PASS |

On A the paired ratios against v4_ref were 3.072958 for speed and 3.181518 for efficiency. Reference vs Turbo matches per 384 were [384, 384, 384], with [3, 3, 3] matching final states per three. The host draft needs zero weights and zero device memory. Width 8 verification uses 430,424,064 bytes for snapshots plus captured workspaces. Search cost excludes index construction and transfers, which are included in end-to-end time.

## 3. Depth under a causal pointer mask

Each seed has 672,513 parameters per arm. Each test scores 2,048 answers. A reaches two hops, B four, and C chooses between them using a validation-calibrated margin. The one-parent attention mask imposes the dependency. This supports a claim about bounded message passing on synthetic histories. It establishes neither natural language generalisation nor convergence to an equilibrium.

| Seed | Arm | Accuracy % | Hard % | Loss | tok/s | tok/J | Repeat parity |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 11 | A | 66.50390625 | 2.97029703 | 1.23677361 | 5424.24647294 | 70.73623462 | PASS |
| 11 | B | 100.00000000 | 100.00000000 | 0.06389505 | 2882.67877836 | 37.51308049 | PASS |
| 11 | C | 100.00000000 | 100.00000000 | 0.06201046 | 3753.90221386 | 48.93721484 | PASS |
| 22 | A | 64.89257812 | 2.44233379 | 1.28666467 | 5436.25967997 | 70.84557419 | PASS |
| 22 | B | 100.00000000 | 100.00000000 | 0.06233354 | 2887.79356688 | 37.68560159 | PASS |
| 22 | C | 100.00000000 | 100.00000000 | 0.06186721 | 3731.65036090 | 48.54653135 | PASS |
| 33 | A | 66.89453125 | 4.23728814 | 1.23845428 | 5447.01711944 | 71.37836137 | PASS |
| 33 | B | 100.00000000 | 100.00000000 | 0.06188975 | 2890.42782313 | 37.85897249 | PASS |
| 33 | C | 100.00000000 | 100.00000000 | 0.06169856 | 3760.18518578 | 49.12712808 | PASS |

| Seed | B-A pp | Hard pp | Margin | Exit % | C/B speed | C/B efficiency | Depth | Quality | Rates and repeats |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 11 | 33.496094 | 97.029703 | 0.250000 | 65.478516 | 1.302066 | 1.301067 | PASS | PASS | PASS |
| 22 | 35.107422 | 97.557666 | 0.250000 | 64.013672 | 1.292120 | 1.288135 | PASS | PASS | PASS |
| 33 | 33.105469 | 95.762712 | 0.250000 | 65.429688 | 1.301620 | 1.290387 | PASS | PASS | PASS |

Five interleaved rounds per seed. Fixed paths each use one graph. C uses two static graphs and a four-byte pinned decision. Each repeated prediction, loss and depth flag was compared in the run. CPU replay also checks the full-output hashes.

## Guard and telemetry

The specified offline 12 GiB idle guard with a 900-second timeout wrapped every GPU invocation. Guard refusals during competing builds did not launch GPU work. NVML sampling includes utilisation, power, event masks, temperature and memory. Each interval uses interpolated endpoints. Stage totals include setup and cleanup, so stage J/token includes overhead and can count mixed activities.

| Stage | Samples | Hz | Mean W | J/token | tok/J | Wh | Allocator peak MiB | Board peak MiB | Live bytes | Post MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| decode-final | 14141 | 100.000016 | 57.722410 | 4.251239 | 0.235226 | 2.267327 | 3074.495605 | 3715.187500 | 0 | 2 |
| decode-paired | 12542 | 99.999913 | 55.858064 | 4.560839 | 0.219258 | 1.945958 | 3074.495605 | 3719.187500 | 0 | 2 |
| depth-11 | 2480 | 99.999698 | 69.511816 | 0.015510 | 64.473785 | 0.478679 | 438.546387 | 1163.187500 | 0 | 2 |
| depth-22 | 2486 | 99.999990 | 69.721859 | 0.015596 | 64.117385 | 0.481339 | 438.546387 | 1163.187500 | 0 | 2 |
| depth-33 | 2551 | 100.000195 | 68.119167 | 0.015635 | 63.958900 | 0.482532 | 438.546387 | 1163.187500 | 0 | 2 |
| micro-pairs | 2327 | 99.999981 | 50.276964 | 0.077374 | 12.924214 | 0.324971 | 2936.447754 | 4771.187500 | 0 | 2 |
| micro-tiles | 2296 | 100.000252 | 52.519122 | 0.079727 | 12.542790 | 0.334854 | 2936.447754 | 4771.187500 | 0 | 2 |
| profile_run-base | 3012 | 99.999824 | 32.915383 | 13.765739 | 0.072644 | 0.275315 | 3026.702637 | 3679.187500 | 0 | 2 |
| quality-final | 5744 | 100.000199 | 50.616027 | 0.202797 | 4.931041 | 0.807582 | 2742.215820 | 3311.187500 | 0 | 2 |
| spec-lookup | 21186 | 99.999985 | 72.816410 | 2.678259 | 0.373377 | 4.285215 | 3304.551270 | 4219.187500 | 0 | 2 |

Peak 4771.1875 MiB (4.659363 GiB). Sum of recorded stage energies 11.683773 Wh. Live final query 2 MiB, 0% GPU utilisation. All stages synchronised, cleared cached allocations and verified zero live bytes.

## Reproduction and hygiene

* WEIGHTS = 0 in the new campaign. Temporary matrices were outside expedition. The initial workspace scan found 2,502 pre-existing files with the listed extensions. Those belong to other work and were left in place. Workspace-wide zero is unmet.
* 1,968,759 bytes in the public directory, below 15 MiB. No logs, bytecode, compiled binaries or weights in the manifest. All CUDA units built with SM 86, O3, conversion warnings and warnings as errors. The build script is in `src/build.sh`.
* The CPU checker verified the local release, corpus and original shards. The original inventory used storage identifiers for the two source shards. The updated input file retains those identifiers and records separately computed file SHA-256 hashes.
* Python static checks found zero bare assertions and zero nested loop variable collisions. The prose checker returned 0 failures and 0 warnings across both public documents.
* CPU isolated, optimised and warnings-as-errors modes each produced summary SHA-256 `14c870962f0b99e2561dfaadc26e0a520ab3d85193c067b555f53f1c296c51d0`. All three reproduced the public results and figure byte for byte.
* Sorted SHA256SUMS contains 76 files. All verified. Manifest SHA-256 `0d7622e921dd1b8fed4e1575fc1df9a4554fba039092627384f4e96ef0647fcd`.

[Public overview](deliverable/README.md) · [Tables](deliverable/RESULTS.md) · [Machine-readable summary](deliverable/results/summary.json)

The [PR archive](v4_turbo_chunk_lut4_and_depth_eq.tar.gz) extracts under the intended experiments directory. Its clean extraction passed the three-mode replay. Archive SHA-256 `c36b4ba559e1b1545f57b0a973440e0d9b70c5b50152f243572ee519985c0a4c`. Removed all 202 generated NF4 matrices after verifying their names against the release inventory. The isolated dependency and lint packages remain outside the project.
