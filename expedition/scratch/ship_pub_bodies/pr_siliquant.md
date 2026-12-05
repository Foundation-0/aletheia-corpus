## Summary

Adds **`studies/beehive-e8-bw16-posttrain-kn/`**, a pure-Python, zero-dependency exact lattice verification and post-training quantization study covering the `RM(1,4) -> E8 -> BW16` parity chain, Beehive `E8 + H64` Voronoi quantization, `PostTrain-KN` harmonic gauge balancing, and `bent_4` NVFP4/INT4 regimes, with a 3-mode isolated CI workflow (`.github/workflows/verify-beehive-e8-bw16-posttrain-kn.yml`).

### Key Components
1. **Exact `RM(1,4) -> E8 -> Lambda_A(RM(1,4))` vs True Index-2 `BW16` Verifier (`int`/`Fraction`):**
   - Enumerates all `32` exact codewords of `RM(1,4)` (`n=16`, `d_min=8`, weight enumerator `{0:1, 8:30, 16:1}`).
   - Verifies the unimodular Gosset lattice `E8` (`det=1`, `240` roots of norm squared `2`, center density `1/16`).
   - Contrasts Construction A `Lambda_A(RM(1,4))` (`vol=2048`, `d_min^2=4`, `32` minimal vectors, center density `1/2048`) against true index-2 Barnes-Wall `BW16` (`sum(v) == 0 mod 4`, `vol=4096`, `d_min^2=8`, exact `4,320` kissing vectors, center density `1/16` — an exact `128x` packing density ratio).
2. **Beehive `E8 + H64` Lattice Quantizer:**
   - Exact orthogonal Sylvester Walsh-Hadamard transform `H64` (`||H^2 - I|| = 4.44e-16`) paired with Conway-Sloane nearest-point `E8` decoding and modulo-`M` Voronoi codes (`0.0` roundtrip error).
   - Benchmarked against true equal-rate symmetric mid-riser uniform scalar `Z1 + H64` (`4` exact levels at `2 bpw`, `16` exact levels at `4 bpw`, explicitly tested for cardinality, symmetry `< 1e-12`, and uniform spacing `< 1e-12`):
     - **`2 bpw` (`m_mod=4`):** MSE `0.225396 -> 0.191760` (**`-14.923%`**).
     - **`4 bpw` (`m_mod=16`):** MSE `0.013610 -> 0.012015` (**`-11.717%`**).
3. **Boundary `PostTrain-KN` (Kempf-Ness Harmonic Gauge Balancer):**
   - Closed-form diagonal and full `GL(k)` SPD Kempf-Ness balancing `(W1, W2) -> (G W1, W2 G^{-1})` minimizing Frobenius energy (`5725.39 -> 180.17 / 132.45`) while preserving exact product `W2 W1` (`8.88e-16` diag / `1.69e-14` GL) and cutting 4-bit PTQ product MSE by `-96.668%` on the synthetic gauge-imbalanced test pair.
4. **`bent_4` NVFP4 / INT4 Benchmark:**
   - Exact `16x16` orthogonal Maiorana-McFarland `bent_4` transform (`orthogonality_err = 0.0`, flat spectrum `|B_ij| = 1/4`):
     - Multi-outlier gap regime: NVFP4 `-64.065%`, INT4 `-3.229%`.
     - Single-spike regime: INT4 `-84.723%` (with the expected logarithmic NVFP4 single-spike sparsity trade-off `-27.392%` documented explicitly).

### Scope & Limitations
- Deterministic pure-Python CPU reference implementation and synthetic heavy-tailed/gauge-imbalanced benchmark (`seed=2026`, `n_rows=12`), with `7` fail-closed input validation controls.
- Single-spike NVFP4 degradation under `bent_4` spreading is reported directly alongside the multi-outlier win.

### Verification
- **3-mode isolated CPU parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** bit-exact pass (`sha256: 405b6f4765ec94eabcbea6af372967b92ac2f4fc10a0f551fee1bf7dc82996b3`).
- **Independent multi-architecture review (Round 2):** unanimous `2/2 PASS` (`P0=0, P1=0`) after enforcing exact `4`/`16`-level mid-riser `Z1` baselines and non-vacuous cardinality checks.
- **CI hygiene:** zero runtime dependencies, zero bare `assert`s, zero `__pycache__`, 100% disjoint from existing open PRs; omitted duplicate `codeql.yml` because default CodeQL setup is already configured on this repository.
