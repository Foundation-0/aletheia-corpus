# FP8 microscaling certificates

Public [repository](https://github.com/Moissanite-Labs/fp8-microscaling-certs) on main, Apache-2.0
Commit `3a932bc48e3f297b5cd8b08e279b6b3fb0510a28`
Clean tree, 20 tracked files, 19 SHA-256 entries plus the manifest
3,224 exact records = 912 codes + 890 RNE/SR intervals + 1,401 packed blocks + 21 analytical witnesses
Independent C11 verification passed for all 3,203 TSV records.
21 unit tests passed in each of three isolated modes. All five Python files had identical stdout across modes.
125/125 distinct source mutants killed. Python and C each rejected 730/730 corruptions.
E2M1 has 16 encodings and 15 rational values including zero. Maximum magnitude 6.
E4M3 peaks at 448 with NaNs 0x7f and 0xff. E5M2 overflows to infinity at 61440 in overflow mode.
E8M0 spans 2⁻¹²⁷ through 2¹²⁷ with 0xff reserved. Covering 49/8 takes scale 2 versus E4M3 scale 9/8.
FP4 sharp absolute and relative errors are s and 1/5 for normals, s/4 and 1 below the normal range.
Double rounding sends 81/64 through 5/4 to 1. Direct E2M1 gives 3/2.
Unscaled H32 preserves pure-spike error. A separate 3/16 gain gives 9× for (5, 0, …, 0).
For (6, 2/31, …, 2/31), 31 nonzeros vanish. H32 cuts squared error from 4/31 to 1/248, exactly 32×.
Scalar, AVX2, AVX-512F and auto matched 488 vectors and 66,748 blocks per path. 1,050 cancellation checks passed.
ASan and UBSan passed 3,389 dispatched and 1,797 scalar-build dot calls plus 1,587 reductions per build.
Median block throughput speedups over scalar, AVX2 then AVX-512F, were 4.26× and 4.31× for MXFP4, 8.46× and 11.37× for E4M3.
Clean make check all passed. Peak child RSS 141,812 KiB including compilation. OMP_NUM_THREADS=1, WEIGHTS=0.
audit-check PASS, including a separate 5/5 script parity run. Zero leaks, bare assertions or bytecode caches.
[Public CI](https://github.com/Moissanite-Labs/fp8-microscaling-certs/actions/runs/48924913577) passed make check on the published commit.
