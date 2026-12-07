Standing open tracker for verified kernel algorithms, deterministic reduction oracles, precision invariants, and hardware verification milestones across **`Moissanite-Labs/silikernels`**.

## Active Verified Milestones

### 1. `[VERIFIED]` DetReduce-Core (`Fix A` / `Fix B2`, `NVFP4`/`MUFU.EX2`, & `DetReduce-TSD`) — PR #23
- **PR & Commit:** https://github.com/Moissanite-Labs/silikernels/pull/23 (`feat/detreduce-core-fix-a @ 9ce31a26ef9e`)
- **Key Verified Results:**
  - `Fix A`: 2-pass per-sequence `ceil_pow2(amax)` + adaptive `Q_safe` `int64` balanced `O(log |G|)` tree reduction achieves `0`-ULP batch, split (`1/2/4/8`), and `20`-permutation invariance under both exact `exp2` and `+/-2 ULP` deterministic `MUFU.EX2`.
  - `Fix B2`: 1-pass `s_glob = 1.0` NVFP4 + `Q_safe` `int64` Split-K GEMM achieves `0`-ULP parity (`|x| <= 2688`).
  - `DetReduce-TSD`: cures `L=2048` Capped-IS `10.0%` ESS collapse to `100%` ESS (`RMSE 0.013212 -> 0.002262`); `5/5` fail-closed controls and negative drift/overflow controls pass.
- **Verification:** `3x -I` bit-exact (`sha256: d1a0610575d12e80bcfb57f3ab5129c10c129ebc93d8e258954509ac9fd11233`); independent multi-architecture review `PASS` (`P0=0, P1=0`).
- **Scope Note:** Pure-Python CPU reference oracle and verification suite; GPU/PTX kernel integration follows separately.
