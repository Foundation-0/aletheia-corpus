Standing open tracker for verified quantization codecs, exact lattice constructions, harmonic gauge balancers, and post-training quantization studies across **`Moissanite-Labs/siliquant`**.

## Active Verified Milestones

### 1. `[VERIFIED]` Beehive `E8 + H64`, Exact `RM(1,4) -> E8 -> BW16` Parity, `PostTrain-KN`, & `bent_4` Study — PR #139
- **PR & Commit:** https://github.com/Moissanite-Labs/siliquant/pull/139 (`feat/beehive-e8-bw16-posttrain-kn @ 586d988d347a`)
- **Key Verified Results:**
  - Exact `int`/`Fraction` lattice chain verifies `RM(1,4)` (`32` codewords, `d_min=8`), `E8` (`240` roots, center density `1/16`), and contrasts Construction A `Lambda_A(RM(1,4))` (`d_min^2=4`, `32` kissing, density `1/2048`) against true index-2 `BW16` (`d_min^2=8`, `4,320` kissing, density `1/16`, exact `128x` density ratio).
  - Beehive `E8 + H64` Voronoi quantization (`0.0` roundtrip error) beats true equal-rate symmetric mid-riser uniform scalar `Z1 + H64` (`4`/`16` verified levels) by **`-14.923%`** at `2 bpw` (`0.225396 -> 0.191760`) and **`-11.717%`** at `4 bpw` (`0.013610 -> 0.012015`, `seed=2026`, `n_rows=12`).
  - `PostTrain-KN` diagonal / `GL(k)` SPD harmonic gauge balancing preserves `W2 W1` (`8.88e-16` / `1.69e-14`) and cuts 4-bit PTQ product MSE by `-96.668%` on the synthetic imbalanced test pair.
  - `bent_4` (`16x16` flat spectrum `|B_ij|=1/4`): multi-outlier NVFP4 `-64.065%` / INT4 `-3.229%`; single-spike INT4 `-84.723%` (honest NVFP4 single-spike trade-off `-27.392%`).
- **Verification:** `3x -I` bit-exact (`sha256: 405b6f4765ec94eabcbea6af372967b92ac2f4fc10a0f551fee1bf7dc82996b3`); independent Round-2 multi-architecture review unanimous `2/2 PASS` (`P0=0, P1=0`).
