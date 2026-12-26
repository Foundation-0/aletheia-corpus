# Number-theoretic sieve certificates

[Foundation-0/number-theoretic-sieve-certs](https://github.com/Foundation-0/number-theoretic-sieve-certs) is public on `main` under Apache-2.0.
Commit `a94f845d4fdee0bb0b8c7663be31b2e068e6f3ba` matches the clean local tree and a fresh public clone.

- All 10,272 records verified. Regeneration was byte-identical in all three Python modes.
- All 34 unit tests passed per mode. All 138 source mutants were killed and all 792 distinct corruptions rejected.
- Five Dirichlet convolutions, the reduced rational density and the prime-power product held through 10,000. Multiplicativity held for 63,869 ordered coprime pairs.
- All 10,000 cyclotomic products passed across 30,407,486 coefficients. The first exception is [x⁷]Φ₁₀₅ = −2. Maximum height was 9.
- Recursive Pratt proofs at 64 and 128 bits used generators 7 and 11. A forged nonprimitive subtree failed.
- Both 64- and 128-bit partial Pocklington proofs passed. For 247 = 13 × 19, base 69 passed the order checks but F² = 36 was insufficient.
- Seven Carmichael numbers passed 18,744 coprime Fermat tests. Base 2 rejected all seven in the strong test.
- Four strong pseudoprimes passed the first one through four prime bases respectively. Base 11 rejected 3,215,031,751.
- Binary64 rounding changed 94,906,371² modulo 94,906,373 from 4 to 3. The Fermat result drifted from 1 to 94,906,372.
- At 1,000,000 the sieve gave π = 78,498, M = 212 and Σφ = 303,963,552,392.
- Scalar, AVX2, AVX-512F and auto matched Python bit for bit on 12 sieve checkpoints and 74,279 inputs per Miller–Rabin base set.
- Five-run medians versus scalar C for sieve, seven bases and twelve bases were 1.51×, 1.71×, 2.10× on AVX2 and 1.50×, 2.27×, 2.64× on AVX-512F.
- Strict C11, ASan and UBSan passed. Peak process RSS was 164,024 KiB during the clean build and full check. OMP_NUM_THREADS=1, WEIGHTS=0.
- `aletheia audit-check` passed on all 25 tracked files. The extended run passed 14/14 Python files with identical stdout across three modes.
- SHA256SUMS covered all 24 other tracked files. Fresh-clone checksums, verification and unit tests passed.
