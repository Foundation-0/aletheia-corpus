**Completed and sealed.** CPU-only execution, with all temporary checkouts removed.

[Deliverable](scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/README.md) · [Receipt](scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/ASTRA_LOCAL49_FAST_ULTRA_RECEIPT.md) · [Peer contributions](scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/peer_contributions/)

### Exact improvements

| Scheme | Before | After |
|---|---:|---:|
| Symmetric 4×4, rank 32, ℤ | 152 | **126 sums** |
| Symmetric 4×4, rank 32, F₂ | 121 | **118 XORs** |
| Symmetric 4×4, rank 30, dyadic | 186 | **157 sums** |
| Skew 4×4, rank 22, coefficient height | 2 | **1** |
| Binary 4×4×5, rank 60 | 232 | **206 XORs** |
| Integer 2×6×8, rank 75 | 307 | **301 sums** |
| Integer 3×8×8, rank 146 | 487 | **485 sums** |
| Oblique 9×11×11, rank 702, maximum denominator | 256 | **16** |

The rectangular improvements beat committed catalogue entries. [Issue 37](https://github.com/dronperminov/FastMatrixMultiplication/issues/37) reports 295 and 482, with its archive unavailable for independent verification.

### Verification

- **90 Lean theorems** across four modules passed `--wfail` and `--fresh`.
- All 58 oblique identities and 117 reduced schedules checked.
- Seven binary decompositions proved obstructed modulo four. Both symmetric lifting cases remain open.
- Two upstream reader fixes staged with passing regression tests.
- All **166 checksums passed**. Strict apros returned zero failures and zero warnings.

No general small-shape rank breakthrough was found. No third-party PRs were opened.