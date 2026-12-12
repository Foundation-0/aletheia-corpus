# Runge–Kutta order and stability verification · 2026-12-11
[Public repository](https://github.com/Foundation-0/runge-kutta-butcher-stability-certs) · main · Apache-2.0
Remote commit `cb7d35c2e75f52476d080634fccfee637b0dec3e` matches local HEAD and anonymous clone.
- Clean local and anonymous public-clone `make check` PASS with OMP_NUM_THREADS=1. Temporary clone removed.
- Public clone took 10.578 s. Sampled process-tree peak RSS 191,604 KiB, largest child 184,316 KiB.
- SHA256SUMS PASS for 4 reproducible JSONL files, 107 rows. WEIGHTS=0.
- 37 trees through order 6 (1, 1, 2, 4, 9, 20). 15 formulas including the embedded update.
- 79/79 required weights exact, 76/87 next-order residuals nonzero, at least one per formula.
- Neumann and determinant results agree on 15/15. All 59 Taylor coefficients exact. 13 Padé forms.
- 6 A-stable, 2 L-stable, 4 algebraically stable, 2 symplectic. Oscillator drift identically zero.
- Explicit five-stage barrier PASS. 14 tree equations, 33 polynomial identities, independent replay yields 1.
- 8 binary32 trajectories verified. At −1000, trapezoidal gives −499/501 and Radau IIA −997/502003.
- Python PASS in all modes `-I -B`, `-I -O -B`, `-I -B -W error`. 436 corruptions and 13 invalid inputs rejected.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agree on 32,771 rows × 14 fields, 0 differing bits.
- Native faults rejected 8,064/8,064. Python checked every native row and all 1,089 complex grid points.
- Public-clone medians over 7 trials of 64 passes, ns/row and speedup on this host.
- Scalar 8.439 (1.000×), AVX2 4.401 (1.918×), AVX-512F 4.337 (1.946×).
- `aletheia audit-check` PASS locally and on public clone. Extra script audit 6/6 PASS, safety scan PASS.
- 23 tracked text files, 0 leaks, host paths, bare assertions, warnings, caches or uncommitted changes.
