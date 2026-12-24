# Polynomial root and stability certificates · 2026-12-11
Public Apache-2.0 repository [Foundation-0/polynomial-root-sturm-certs](https://github.com/Foundation-0/polynomial-root-sturm-certs)
Remote `main` SHA `7676f864ea7399c55dcc209ca870681d6d3447cd` matches local HEAD and anonymous clone.
- PASS local and fresh public clone `make check`, OMP_NUM_THREADS=1, clone peak RSS 144,988 KiB. Clean tree. Temporary clone removed.
- PASS all 3 Python modes `-I -B`, `-I -O -B`, `-I -B -W error`. Zero warnings.
- PASS deterministic regeneration and SHA256SUMS for 5 JSONL files, 156 records.
- 56 square-free cases, 495 sign-changing brackets, 10,511 bisections, 9 multiplicity cases and 7 conditioning records.
- PASS Descartes for both signs, Cauchy and Fujiwara. Raw repeated endpoint gives −1 on (1,3/2], reduced count 0.
- W20 real roots 20 → 10, five new conjugate pairs, relative change 1/1761607680.
- Mignotte degrees 6, 8, 10 give six binary32 collisions. Gap below scale near rational tangency, between 2× and 3× scale at a=1024.
- 36 stability cases, 251 Hurwitz and 251 Schur–Cohn minors, 242 Jury margins.
- PASS strict C11, ASan + UBSan, 48 chains, 9,090 points, 46,294 Horner values and 2,048 mixed inputs.
- Zero differing bits across scalar, AVX2 and AVX-512F. Rejected 828 Python and 2,169 native mutations per run.
- Clone Horner/V speedup over scalar, degree 8, 135 points — AVX2 1.53×, AVX-512F 2.43×.
- Clone Descartes/Cauchy speedup, degree 20, 2,048 inputs — AVX2 2.32×, AVX-512F 3.52×.
- PASS `aletheia audit-check` and extended safety scan. WEIGHTS=0. Zero bare assertions, caches, host paths, secrets, internal IDs or vendor names in code or README.
