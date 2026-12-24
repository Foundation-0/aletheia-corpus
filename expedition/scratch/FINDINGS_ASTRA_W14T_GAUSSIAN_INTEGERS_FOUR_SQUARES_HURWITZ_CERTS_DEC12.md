# Gaussian integers, Hurwitz quaternions and sums of squares · 12 December 2026
[Public repository](https://github.com/Foundation-0/gaussian-integers-four-squares-hurwitz-certs) · Apache-2.0 · WEIGHTS=0
Local, public main and anonymous clone HEAD matched `1625e1d825be3eac60afca1d3cc3a21734da9b29`.
- All 147 primes congruent to 1 modulo 4 through 2,000 passed Cornacchia splitting.
- Of 4,097 integers from 0 to 4,096, 1,198 admit two squares and 3,415 admit three. The other rows carry 2,899 inert-prime and 682 descent certificates.
- Four squares covered all 4,097 rows. Jacobi counts agreed for 1–4,096, with one tuple at zero and 82,803,705 signed ordered tuples overall.
- Each ring passed 4,096 divisions. Both norm identities, ij = −ji, the Lipschitz hole and the Hurwitz half bound passed.
- The exact norms 9,007,199,326,062,756 and 9,007,199,326,062,757 share binary64 bits `0x4340000002202452`.
- Three isolated oracle modes reproduced identical tables, batch, stdout and SHA256SUMS. Manifest SHA-256 `21fa2bacebc50225c8003c800fe081a047260169f83c41222704582d57dedea6`.
- Strict C11, AVX2 and AVX-512F matched the oracle with 0 differing bits over 65,551 × 16 fields and lengths 0–65. ASan and UBSan passed.
- R5 killed 16/16 Python source and 41/41 certificate mutations, plus 27/27 native mutations per build. Both builds rejected 39/39 text and 19/19 batch fixtures.
- Seven-trial single-thread CPU medians over 96 passes, local scalar 11.418 ns/row, AVX2 2.979 (3.832×), AVX-512F 2.925 (3.904×).
- Anonymous clone medians were 14.081, 3.968 (3.549×) and 3.398 (4.144×) ns/row respectively.
- Local and anonymous `OMP_NUM_THREADS=1 make check` and `aletheia audit-check . --scripts oracle.py` passed. Both source safety scans passed. The temporary clone was removed.
