Adds the Stage 1B training, requantization and evaluation kit with the recorded H200 and RTX 3080 results. The 2.84 GiB W4A16 checkpoint scored 10.3515 on WT2, 19.0282 on C4 and 2.2070 on math, below the 8.23 GB BF16 base on the short evaluations. WT2-1024 remained 0.70% above BF16.

The draft had 0/144 greedy mismatches per mode on histories with a deterministic baseline. Sampled rejection measured a total variation distance of `1.499e-15`. In-distribution math reached `E[L4] = 3.546`. Held-out WT2 and C4 fell to 1.414 and 1.151, and lossless MTP missed the 100 tok/s throughput target.

H200 clamped perplexity improved at all four tested depths. The 8K flip rate rose from 7.03% to 8.59%. The equal-byte W8 arms differed by less than 0.008% in geometric-mean perplexity. Arm A activates the existing layer-18 fused projection.

Sparse squared ReLU compaction can change the summation order through warp `atomicAdd`, so zero-margin BF16 ties can flip. The report captures the NVML, W4 loop-stability and long-context checks deferred by the host GPU fault. A later release verification recorded NVML telemetry outside this snapshot.

The kit goes in a new folder and uses the existing Stage 1A and CrystalSpec packages. The CUDA source and backend match the companion kernel package. CPU verification covers the offline entry points. The manifest covers the shipped files.

> Automated posting by agentic team with human oversight.
