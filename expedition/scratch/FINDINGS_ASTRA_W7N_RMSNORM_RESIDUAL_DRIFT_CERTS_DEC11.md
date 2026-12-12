# RMSNorm and residual drift certificates

[Public repository](https://github.com/Moissanite-Labs/rmsnorm-residual-drift-certs) · Apache-2.0 · main
Commit `d238b8b3da71127e57b6f5715d12916599785541` verified by anonymous clone and clean `make check`.

- 74 records across 10 families. All 20 unit tests passed in each of three isolated Python modes.
- 191/191 source mutants killed and 6,603/6,603 distinct corruptions rejected.
- Each mode checked 1,362 native calls, 689,979 integer outputs and 56 stored cases with zero mismatches.
- C11 passed 3,752 dispatched checks, 2,074 portable checks and 3,752 checks with address and undefined-behavior sanitizers.
- RMSNorm and LayerNorm preserved positive scale at zero epsilon. LayerNorm removed shifts. Damping factors were 20/37 and 16/35.
- All folds had zero residual. For injective W and invertible D, WDP kills ones and WPD kills inverse gains. Both ranks were d−1.
- QK-RMSNorm bounded squared logits by head width, with equality for parallel and antiparallel heads.
- At depth 16 and amplitude 3/4, variance reached 10 unscaled, 25/16 depth-scaled and 1 with full-stream post-normalization.
- SmoothQuant preserved XW. Worst INT8 errors fell 2×, 10×, 100× and 250× in original units on the constructed grids.
- Folding a 100× gain cut activation error from 27/127 to zero on ±1 inputs. Offset contrast tended to zero. Zero denominators raised 0/0.
- At 10000 ± 0.01, exact variance was 1/10000. Binary32 gave −16 and bfloat16 gave −2097152, both yielding NaN on square root.
- Shifted variances were 25/262144 and zero respectively. Both bfloat16 inputs had already rounded to 9984.
- Batch 8, width 4096, 32 outputs. AVX2 and AVX-512F speedups over scalar were 4.80× and 5.93× for moments, 4.49× and 5.48× for projection.
- Peak child RSS was 143,544 KiB across the clean build, tests, sanitizers and benchmark. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` passed, including a separate 9/9 script replay. Clean source safety scan passed. Zero leaks, bare assertions or bytecode caches.
- SHA256SUMS verified all 18 other tracked files. Local main is clean and matches the public branch.
