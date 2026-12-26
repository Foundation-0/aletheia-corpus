# Dirac gamma and Clifford algebra verification
[Foundation-0/dirac-gamma-clifford-algebra-certs](https://github.com/Foundation-0/dirac-gamma-clifford-algebra-certs) is public under Apache-2.0.
Remote `main` and clean local HEAD match `6224a6fc13abeaf7d5d24f1d91d282217299d51f`.
- Fresh anonymous clone passed `make check` in 7.46 s with OMP_NUM_THREADS=1 and peak RSS 137,284 KiB. Clone removed.
- Both Python verifiers passed `-I -B`, `-I -O -B` and `-I -B -W error` with identical results across modes.
- Three frames passed exact Dirac, Weyl and Majorana similarity and adjoint checks.
- Per frame, 16 Clifford pairs, rank 16, 256 dual pairings and 85 contraction coefficients passed.
- Per frame, 4 singleton, 16 pair, 64 triple, 256 quartet and 256 axial quartet traces passed.
- Per frame, 36 Lorentz brackets, 24 generator actions, 6 boosts, both chiral projectors and bilinear decompositions passed.
- Per frame, 80 rational momenta and 32 positive-mass cases passed both projector and spin-sum checks.
- Complex matrix sizes 1, 2, 3 and 5 excluded. Odd spacetime centrality verified in dimensions 3 and 5.
- Three regenerated JSONL files matched SHA256SUMS byte for byte (3 frames, 256 tuples, 80 momenta).
- Strict C11 release and ASan + UBSan passed scalar, AVX2 and AVX-512F with zero differing bits.
- Each backend checked 256 dense products, 48 pairs, 768 ordinary and 768 axial quartets, and 49,152 slash components.
- Each backend passed 12,288 dispersion, 12,288 contraction and 12,288 on-shell idempotence checks.
- Mutation detection passed 24/24 dense Python, 6/6 Pauli words and 9/9 per C backend.
- Pinned dense multiplication medians over 7 × 131,072 products were 65.01 ns scalar, 49.51 ns AVX2 (1.313×) and 41.77 ns AVX-512F (1.556×).
- `aletheia audit-check` PASS. Extended scan PASS, 2/2 scripts, zero bare asserts, caches, leaks or safety findings.
- WEIGHTS=0. All 17 tracked files are text. No host paths, secrets, internal identifiers or vendor/model names detected.
