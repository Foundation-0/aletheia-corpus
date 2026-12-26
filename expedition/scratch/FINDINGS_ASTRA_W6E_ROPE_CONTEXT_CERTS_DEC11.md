# RoPE context certificates

[Moissanite-Labs/rope-context-certs](https://github.com/Moissanite-Labs/rope-context-certs) · public main · Apache-2.0
Commit `e0c75f084df77d62be599aa15c300507b605aec5`

- 91 records comprise 24 exact, 4 batched, 8 scaling, 5 obstruction and 50 Q14 cases.
- 35 Python tests passed in each of three isolated modes. All 11 Python files passed parity checks.
- Killed 128/128 source mutants (73 changed outputs, 55 rejected valid inputs). Rejected 1,024/1,024 corrupt records.
- Orthogonality, determinant, norm, relative position, shift and affine key-bias residuals were all zero over Q.
- All 72 batch scores and 8 squared Frobenius norms survived translation through context 65,536.
- All 8 rational NTK and YaRN schedules preserved order. The wavelength proxy was 1/t.
- Quarter turns aliased positions 7 and 32,775 at −5. Scaling t from 2 to 1 aliased 1 and 8,193 at 5.
- A counterfeit block lost 7/25 of squared norm. Squared positions changed 4 to 44/25. The bad ramp inverted two bands.
- At L=65,536 incremental binary32 norm, orthogonality, shift and phase errors were 0.043209, 0.0033238, 0.055099 and 0.00073171 rad.
- Incremental binary64 errors were 3.9967e−11, 3.0743e−12, 5.0953e−11 and 3.0279e−12 rad. Both exact controls stayed at zero.
- C11 scalar, AVX2, AVX-512F and auto matched Python in every Q14 output bit for widths 64, 70, 96, 128 and 134.
- At width 128 scalar beat Python by 344×. AVX2 and AVX-512F beat scalar by 3.14× and 3.42×. AVX-512F beat Python by 1,176×.
- Single-thread peak RSS was 21,836 KiB for the benchmark and 137,640 KiB for the largest build/check process.
- Native scalar-only and dispatched builds passed, including 69 widths per path. Address and undefined-behavior checks passed.
- audit-check PASS. WEIGHTS=0. All 19 payload hashes verified. Clean main, no caches, leaks or bare assertions.
