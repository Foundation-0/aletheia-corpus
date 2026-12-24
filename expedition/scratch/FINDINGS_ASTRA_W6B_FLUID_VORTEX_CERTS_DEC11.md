# Fluid vortex certificates
[aska-physical/fluid-vortex-certs](https://github.com/aska-physical/fluid-vortex-certs) is public on main under MIT (2026).
Commit `9622dccfe5c101ca6800e54e555914ca3f4417a6` matches the clean local tree and anonymous clone.

- 50 records cover 10 vortex configurations, 16 rings, 6 MAC grids and 18 flow cases.
- 50 unit tests passed in each of the three isolated modes. All 14 Python files passed strict parity.
- Killed 187/187 source mutations and rejected 1,724/1,724 distinct corruptions, including 1,196 scalar edits.
- The (3,5,−15/8) triangle collapses at t/(2π) = 8584/105. Its mirror expands.
- Thomson rings have stable spectra through 6, marginal modes at 7 and instability from 8. Unit octagon mode 4 gives λ² = 8.
- All MAC component inner products vanish. A wrapped loop retains circulation −7/5 under pressure projection.
- Binary64 loses one impulse unit, flips the virial from −15 to +128 and leaves peak projected divergence 1/2 instead of zero.
- Scalar, AVX2 and AVX-512F match Python with zero differing bits across 73 grid shapes and 39 source counts.
- AVX2 grid speedups were 525.31× vs Python and 1.56× vs scalar C11. Pairs reached 311.68× and 1.81×.
- AVX-512F grid speedups were 487.71× and 1.45×. Pairs reached 278.56× and 1.62×.
- Single-threaded benchmark peak RSS was 34.07 MiB. The fresh build and check peaked at 133,340 KiB per process.
- audit-check PASS. Host hygiene and safety scans passed. WEIGHTS=0. No bytecode, leaks or bare assertions.
- All 23 manifest entries verified from the public clone. Rebuilding the corpus produced no changes.
