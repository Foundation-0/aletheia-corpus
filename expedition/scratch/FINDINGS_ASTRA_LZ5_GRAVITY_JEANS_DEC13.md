# Multi-fluid Jeans inertia and symplectic virial certificates

- PR https://github.com/Foundation-0/gravity/pull/37 is open and mergeable against main.
- Commit `294abc924f29cdd2049654d762869177d6c86788` on `feat/symplectic-virial-jeans-schur-certs`.
- Remote commit tree and certificate bytes match the local commit. All nine additions are under the study directory.
- Lean 4.36.0 checked 120 theorems with empty axiom dependencies. Clean build and fresh replay both returned 0.
- Peak RSS was 216,964 KiB for the build and 150,836 KiB for replay.
- All three isolated Python modes and both C11 builds reproduced the same 51 records byte for byte.
- All 1,096 mutations were rejected in each mode, with zero false accepts.
- Optimized C11 verified 100,000 four-fluid instances at 1,326,678 checks/s. Address and undefined-behavior sanitizers passed.
- The exact margins ±2⁻⁵⁴ both round to zero in binary64.
- SHA-256 of certificate.json is `257d4cb7a4549a26e8925fd2470f207faaf1d8d19fe47c2404f7296e127914b7`.
- Safety, host hygiene, Lean and three-mode parity audits passed with zero findings.
- No remote checks were reported. The repository workflows filter on other directories.
