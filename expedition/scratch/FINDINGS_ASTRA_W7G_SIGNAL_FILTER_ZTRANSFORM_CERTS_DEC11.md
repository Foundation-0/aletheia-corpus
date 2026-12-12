# Signal filter certificates

- [Public repository](https://github.com/aska-physical/signal-filter-ztransform-certs) on `main`, Apache-2.0.
- Commit `2c6492630d5ff8516d93e61f422caf093934d121` matches remote HEAD.
- Fresh checkout passed `make check` in 18.73 s. Peak child RSS was 142,872 KiB with one thread and WEIGHTS=0.
- 34 records, 49 unit tests per mode, 11 Python files across all three isolated modes. All passed with identical standard output.
- 147/147 source mutations killed and 1,270/1,270 distinct corrupt records rejected.
- Jury found 5 stable cases, 3 unit-circle witnesses and 3 exterior witnesses. C checked 38 denominators by Schur–Cohn minors.
- Six Tustin round trips had zero residual, with 9 pole images, 36 warp samples and 11 all-pass identities across both stability families.
- FIR I–IV endpoint zeros and full convolutions passed. Hadamard, Haar and Chebyshev energies were 37/16, 409/288 and 89/128.
- Direct I, transposed II and normalized lattice matched at orders 2–4 on 16 impulse and 16 step samples each.
- Signed 12-bit and binary32 direct forms at orders 4 and 6 escaped into (1.01, 2). All four rounded SOS and lattice designs stayed stable.
- Poles −3/4 and −1/4 give exact decay. Rounding repeats the state (1, −1) at steps 4 and 6. Alias energy fell from 16 to 0. The forged causal all-pass failed at pole 2.
- Scalar, AVX2, AVX-512F and auto matched the independent integer oracle on 496,176 output and state words per run, zero differing bits.
- Measured AVX2 / AVX-512F speedups were 5.52× / 8.86× for 127-tap FIR and 2.79× / 7.05× for four SOS sections over 32 channels.
- Strict C11, scalar fallback, address and undefined-behavior sanitizers passed. SHA256SUMS covers all 25 other tracked files.
- `aletheia audit-check --json` PASS. Extended parity audit passed 11/11 scripts. No leaks, bytecode caches or bare assertions. Working tree clean.
