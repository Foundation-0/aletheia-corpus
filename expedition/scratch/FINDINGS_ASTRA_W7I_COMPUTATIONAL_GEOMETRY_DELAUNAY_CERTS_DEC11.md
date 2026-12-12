# Computational geometry and Delaunay certificates

[Public repository](https://github.com/Foundation-0/computational-geometry-delaunay-certs) · Apache-2.0 · main
Commit `4fd4a6ac7093928c07887798dca3f3079a3c6a63` matches the clean local tree and public HEAD.

- Verified 292 records, including 64 each for orient2d, orient3d, incircle and insphere. Each had 31 positive, 31 negative and 2 zero determinants.
- The other records cover 12 strict hulls, 12 complete meshes, 8 Pick certificates and 4 floating-point obstructions.
- All 120 triangles were CCW. All 12 meshes satisfied Euler with the exterior face. Replayed 87 strict Lawson flips, including +24 → −24.
- Local incircle tests gave 121 strict passes and 20 ties. Global tests gave 1,344 strict passes and 112 ties.
- All 120 rational circumcenters had equal squared radii to their corners. All 141 dual dot products vanished, including 20 collapsed dual edges.
- Independent scanline counts confirmed Pick, including a concave polygon with 2A = 56, I = 12 and B = 34.
- Binary32 and binary64 each inverted a +1 orientation, produced false zeros and forced AC → BD → AC. Exact incircle stopped at AC.
- Each of three isolated Python modes passed 33 unit tests, killed 122/122 source mutants and rejected 797/797 distinct corruptions.
- Each mode compared 25,767 orient2d and 31,873 incircle signs per path across 47 batches per predicate. All 230,560 comparisons agreed bit for bit.
- Strict C11, scalar-only, address and undefined-behavior sanitizer builds passed. Coordinate bound is ±14,000.
- At 4,096 rows, AVX2 and AVX-512F reached 7.38× and 8.76× scalar for orient2d, 4.67× and 5.80× for incircle.
- A fresh anonymous clone passed `make measure` with peak child RSS of 140,388 KiB. Single-threaded, WEIGHTS=0.
- `audit-check` passed. Extended parity passed 9/9 scripts with identical stdout. Zero leaks, caches or bare assertions.
- SHA256SUMS verified all 25 other tracked files.
