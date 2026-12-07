## Summary

Adds **`detreduce_core/`**, a pure-Python, zero-dependency reference oracle and deterministic CPU verification suite for order-invariant floating-point and block-quantized reductions (`Fix A`, `Fix B2`, `NVFP4`/`MUFU.EX2`, and `DetReduce-TSD`), together with a 3-mode isolated CI workflow (`.github/workflows/verify-detreduce-core.yml`).

### Key Components
1. **`Fix A` (2-Pass Per-Sequence Power-of-2 Amax + Adaptive `Q_safe` `int64` Tree Reduction):**
   - Computes per-sequence global scale `ceil_pow2(amax) / (6.0 * 448.0)` so NVFP4 block-16 scales are strictly invariant to batch size, sibling sequences, and element order (`0`-ULP batch invariance; eliminates dynamic batch-amax leakage).
   - Selects exact integer radix `Q_safe = clamp(62 - ceil_log2(N) - e_max, -60, 52)` with fail-closed `int64` overflow detection (`int64_tree_sum_checked`).
   - Reduces Split-KV attention denominators and weighted values via balanced `O(log |G|)` `int64` trees with `0`-ULP bit-identity across KV splits (`1, 2, 4, 8`) and `20` random permutations under both exact `exp2` and a `+/- 2 ULP` deterministic `MUFU.EX2` model.
2. **`Fix B2` (1-Pass Unit-Scale Tile-Invariant Split-K GEMM):**
   - Uses `s_glob = 1.0` with exact OCP FP8 E4M3 per-16 block scales and `Q_safe` `int64` Split-K reduction for `0`-ULP split-K parity in a single pass within operational FP32 range (`|x| <= 2688`).
3. **`DetReduce-TSD` (RL Rollout-vs-Trainer Parity Model):**
   - Quantifies Train-Sample Divergence (TSD) readout bias and Effective Sample Size (ESS) collapse under floating-point logit drift (`No-IS` and `Capped-IS cap=10`) versus exact `0`-ULP parity (`L=1024` RMSE `0.009667 -> 0.002185`; `L=2048` `Capped-IS` `10.0%` ESS collapse cured to `100%` ESS and RMSE `0.013212 -> 0.002262`).
4. **Adversarial Negative Controls:**
   - Dynamic batch-amax leakage (`4/4` digests, `8.25e6` ULP vs `Fix A` `1/4`, `0` ULP), naive `Q=30` `int64` overflow (`L1/2^63 = 1.1921` vs `Q_safe=28`, `0.2980`), FP32 permutation drift (`17/20` digests vs `Fix A` `1/20`), and `5/5` fail-closed input checks.

### Scope & Limitations
- Pure-Python CPU reference oracle and verification suite (no GPU kernel compilation in this PR).
- `safe_radix_shift` clamps `Q_safe` to `[-60, 52]`; magnitudes beyond operational FP32 range (`N * max|x| > 2^122`) are caught fail-closed via `int64_tree_sum_checked` overflow detection.

### Verification
- **3-mode isolated CPU parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** bit-exact pass (`sha256: d1a0610575d12e80bcfb57f3ab5129c10c129ebc93d8e258954509ac9fd11233`).
- **Independent multi-architecture review:** `PASS` (`P0=0, P1=0`).
- **CI hygiene:** zero runtime dependencies, zero bare `assert`s, zero `__pycache__` artifacts; omitted duplicate `codeql.yml` because default CodeQL setup is already configured on this repository.
