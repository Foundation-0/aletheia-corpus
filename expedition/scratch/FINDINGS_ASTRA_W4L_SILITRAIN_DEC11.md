# Exact orthogonal ES and prefix reuse

- Local checkout `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4l-silitrain` on `astra63/exact-orthogonal-es-cert`
- Clean commit `6d2b3794f1ee686e4149725d0643254db17b2f5b` from `fa02cb3`
- Manifest SHA-256 `4b12c6e7a336cb4fb85132af83c97e20c8f030d517b1a297739396dee4bb7114` verified 68/68 via `sha256sum -c SHA256SUMS`.
- CPU only, offline, WEIGHTS=0, no pushes, PRs or proof builds. Original checkout unchanged.

## Exact findings

- For nonzero gradients at d=8, P=4, HD trace variance divided by i.i.d. signs is 4/7 and by Gaussian is 4/9 for isotropic, spiked and reciprocal spectra. Padded d=10, n=12, P=6 gives 6/11 and 54/121.
- All 12 quadratic witnesses recovered Hθ+g (g at zero) with residual 0. Square P=d at 1, 4, 8 and 12. Padded (d,P)=(5,8),(10,12). Pair subtraction cancels even terms.
- At d=4 rows 0,1 miss e₀−e₂. Fresh D restores the mean, yet 8/16 draws still miss. The full mixed cubic at zero gives ±e₃ with MSE 1 at unit scale.
- Frozen causal state and KV reuse gave zero integer/rational residual and 0 ULP in binary32/64 over 44 outputs per mode. Native residual-stack drift was zero.
- For d=4, P=2 and fresh D, the tested quadratic gain slices have strict η limits 1/4 (pre-norm) and 4 (sandwich). At 9/8 of either limit the energy factor is 41/32. Half-limit stationary MSE with ±1/64 reward noise is 1/512 and 1/2 respectively.

## Execution

- C11 `-O3 -Wall -Wextra -Werror` and ASan+UBSan, scalar and AVX-512F, matched 143,976 exactly representable binary64 coordinates at 0 ULP and 66 integer gradients exactly per build/path.
- Full 32-pair updates on −‖θ‖² include RNG and both scores. At d=4096,8192,16384,32768,65536 the median HD speedups vs dense Gaussian were 7.928×, 7.468×, 7.047×, 6.410×, 7.664× on a shared CPU.
- HD medians were 407, 808, 1370, 3208, 11065 µs and 2.407, 2.434, 2.883, 2.472, 1.439 effective GFLOP/s. See `results/benchmark.csv` for five runs per path.
- 35/35 tests passed, 128/128 distinct mutants killed (98 Python, 30 C). Three isolated replays plus optimized warnings-as-errors were byte-identical.
- Report SHA-256 `fdf3c01ec5bb762cfe26647db4cb918ee61705a0b450881f70b4fc339373187c`. Peak per-process RSS including compilation was 154,720 KiB for the isolated replays and 156,576 KiB across all metered verification runs.
- N0 covers classical orthogonal ES, FWHT and variance bounds. N1 covers the local exact certifiers, aliasing counterexamples and C implementation. See `WHY_ANALYSIS.md` for assumptions and limits.
