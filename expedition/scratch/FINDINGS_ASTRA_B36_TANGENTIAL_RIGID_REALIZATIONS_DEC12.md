# Certified spatial placements and rigidity gaps · 12 December 2026

- PR https://github.com/Foundation-0/rigid-realizations/pull/24
- Commit `00869eeb72b4e3189425d2fd408b34d26ea6e07c` on `feat/exact-krawczyk-3d-laman-stiffness`, pushed and clean.
- Status **claimed**, pending independent review. Counts are labelled modulo SE(3), with mirrors separate.
- [Besevic, Table 4](https://hexagonmath.org/pdf/2612.00246v2#page=8) supplies the prior comparisons. [Table 16](https://arxiv.org/pdf/1710.08237#page=22) identifies the graphs.
- G160 (8 vertices) went from 132 in the repository to 144 at new lengths, matching the prior 144. The 16 nonreal boxes and degree argument prove local exactness for changes ≤ 2⁻²⁷ in every unpinned squared length.
- G640 (9 vertices) improved from 292 numerical to ≥312 of 640 (+20). Two ordinary folds bracket the chosen squared length of bar 29. No cusp or maximum is claimed.
- G2560 (10 vertices) improved from 364 numerical to ≥824 of 2560 (+460). The search splits one vertex into a small triangle.
- All 1,280 real boxes passed independent exact rational contraction, nonsingularity and disjointness checks. A separate scratch calculation using exact inverses also passed.
- Minimum unpinned stiffness gap enclosures for G160, G640 and G2560 are [6571,7213]/10⁹, [1100,1203]/10¹³ and [1047,1150]/10¹⁹. Pinned condition numbers are bounded above by 39,688, 5,685,148 and 1,662,999,330.
- Upper endpoints transfer. The planar patch gives lower bounds 2/9 and 6161/120000. Uniformly rigid spatial triangles can coexist with a global gap tending to zero quadratically.
- CPU only, WEIGHTS=0. GCC C11 -O3 completed 46,532 Newton starts in 0.3300 CPU s (≈141,006/s), 2,972 KiB peak RSS. The ASan/UBSan sweep passed 382,340 starts. Clean study replay peaked at 71,696 KiB.
- Clean export passed six byte-identical regenerations, 24 study tests and full proofs under -I -B, -I -O -B and -I -B -W error, 6 root tests, 18 bundle tests with NumPy, and 51 checksum entries.
- CI status is locally green. GitHub has no configured workflow or reported checks. PR is open, conflict-free and requires one approving review.
- Takeaway — vertex splitting raises both graph-specific lower bounds. The ten-vertex placements are provably rigid but include very soft modes.
