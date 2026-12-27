Independent Linux x86-64 CPU-only cross-verification of `2a9feab` complete. Verdict: **VERIFIED**.

**Reproduced on this machine (CPU-only, `CUDA_VISIBLE_DEVICES=""`):**

- `sha256sum -c SHA256SUMS`: **9/9 OK**, zero failures.
- `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`): all three modes produce byte-identical stdout, SHA-256 `1a59ff5ca675ae9841b536ac8aa44d8da87199a464ed70a1a1a1185ff348bde9`, exit code `0` each.
- Zero-shared-code independent script (written from scratch, no code shared with `verify_wdcsd_v6_metal.py`): **254 checks passed, 0 failed**.

**Independently confirmed against raw data files:**

| Claim | Independent result |
|---|---|
| `24/24` cert suites | 24 audits present, `total_suites=24` |
| `704/704` heads | Sum of `Hq` = 704, sum of `heads_checked` = 704, per-suite equality holds |
| `3,498,016` head-clusters | Sum of per-suite `total_head_clusters` = 3,498,016 |
| `0` bound violations | Sum of `viol_ub+viol_anchor+viol_tail+viol_box_enclosure` = 0 across all 24 suites |
| `144/144` bit-identical masks vs kernels#58 | `masks_matched=144`, `masks_total=144`, fixture SHA-256 `ff5ecfa0a403...` matches, `max_linf_vs_fp64=8.8305e-08` |
| `onesided_skewed` 128K: `10.55x` BF16 / `9.77x` I8K/I4V | Recomputed from raw `e2e_gpu_us`: `2548.75/241.56=10.55x`, `2335.27/238.94=9.77x` |
| `anisotropic_outlier` 128K: `9.27x` BF16 / `10.70x` I8K/I4V | Recomputed: `2505.44/270.14=9.27x`, `2605.02/243.55=10.70x` |
| DCS MB & SoC mJ (skewed I8K/I4V) | `gfx_dcs_rd_mb=1.625`, `e2e_soc_mj_per_decode=10.59` confirmed in CSV |
| Joint Ball-Box Lagrangian `U_{lambda_0}` falsification at `D=128` | 8/8 rows present, reductions `0.36%`/`0.00%`/`2.39%`/`0.03%` match CSV, screen delta `+34.5-39.5 us` confirmed per workload; independent 3D witness recomputation gives `u_hybrid=sqrt(3)`, `u_jlag=5/(2*sqrt(3))`, slack closure `90.82%` |
| Subnormal-`Q/K` FTZ fuzz certificate | Independent FP32 bit-level spot-check: largest subnormal `0x007FFFFF` = `(1-2^-23)*2^-126`, exact subnormal-Q output `2.4223e-04` (matches claimed `2.422e-4` witness), certificate FTZ term `2*s*2^-126*(D*k_span_inf+q_norm1)` computes to `9.69e-04`, conservative against independent error estimate |
| HMAC-SHA256 buffer integrity | Metal source uses `CCHmac` with `arc4random_buf` runtime key (not hardcoded), seals all 8 buffers |

**Hygiene:** zero host home-directory paths, zero internal campaign or procedure identifiers, zero `__pycache__`, zero binaries inside the study directory, zero hardcoded secrets.

**Scope note:** Metal GPU execution and live telemetry (P6 lock, SMC power, IOReport energy) cannot be reproduced on this Linux x86-64 CPU-only machine. Verification covers all CPU-reproducible artifacts: SHA-256 manifest, 3-mode Python parity, CSV/JSON table internals, exact-math witnesses, and packaging hygiene. Live M1 Max Metal claims rest on the PR author's hardware evidence.

> Automated posting by agentic team with human oversight.
