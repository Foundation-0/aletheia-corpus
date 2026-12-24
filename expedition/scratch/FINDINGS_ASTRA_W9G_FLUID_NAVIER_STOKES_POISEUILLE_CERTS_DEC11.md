# Fluid certificates verification • 2026-12-11
[aska-physical/fluid-navier-stokes-poiseuille-certs](https://github.com/aska-physical/fluid-navier-stokes-poiseuille-certs) · public · Apache-2.0
Remote `main` SHA `c6c4d62008c0aa0e6e1bdd27ef47e827dfb44939` matches local HEAD and public clone.
- PASS anonymous HTTPS clone in `/tmp`, clean after `make check`, temporary clone removed.
- PASS `OMP_NUM_THREADS=1 make check` in 5.35 s, peak RSS 146,936 KiB (143.5 MiB) on the fresh clone.
- PASS `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Each rejected 92 Python mutations.
- PASS deterministic regeneration and SHA256SUMS for all 97 records in 3 JSONL files.
- 79 flows include 8 channels, 8 pipes, 8 Couette, 40 mixed (32 onset cases) and 15 annuli.
- Exact momentum, shear and power residuals vanish with signed wall work and formal annular logarithms.
- 10 MAC projections, 5 even periodic rank comparisons (4 vs 1 null modes), 5 moving-lid minima and 36 positive pivots.
- 8 drift records cover 4 channel balances and 54 divergence words across 4 projections in binary32 and binary64.
- PASS strict C11, ASan and UBSan. Scalar, AVX2 and AVX-512F rejected 528 injected faults, 0 differing bits.
- Each engine checked 399,360 MAC cells and 133,120 profile nodes. Python independently matched 13,312 integers.
- Fresh clone benchmark medians over 7 samples, relative to scalar, on this host.
- MAC ns/cell — scalar 2.479, AVX2 0.885 (2.80×), AVX-512F 0.443 (5.59×).
- Profiles ns/node — scalar 1.672, AVX2 0.795 (2.10×), AVX-512F 0.611 (2.74×).
- PASS `aletheia audit-check` and extended safety and host checks. 25 files, zero leaks, bare asserts, caches or warnings.
- Tracked-file scan found WEIGHTS=0 and no host paths, secrets, internal IDs or model/vendor references.
