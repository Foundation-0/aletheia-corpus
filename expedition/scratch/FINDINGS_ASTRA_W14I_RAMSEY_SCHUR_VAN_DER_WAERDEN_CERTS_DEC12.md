# Exact colouring certificates · 12 December 2026
[Public repository](https://github.com/Foundation-0/ramsey-schur-van-der-waerden-certs) · Apache-2.0 · WEIGHTS=0
Remote main and anonymous HEAD both equal `ed43f3b274da7cf38e56e17616b9971ad344d966`.
- 25 results comprise 8 exact numbers, Goodman's bound, the Schur recurrence and 15 first-moment cut-offs.
- R(3,3)=6, R(3,4)=9, R(4,4)=18. Of 32,768 K6 colourings, 1,760 attain the minimum of two monochromatic triangles.
- S(1..3)=1,4,13. S(r+1) ≥ 3S(r)+1 gives a 40-point partition. W(2;3)=9 and W(2;4)=35. All 28 valid words of length 34 fail to extend.
- Erdős n_max for k=3..17 is 3, 6, 11, 17, 27, 42, 65, 100, 152, 231, 349, 527, 792, 1186, 1771.
- 6 colouring counterexamples comprise 3 single flips and 3 first-fit failures. 3 binary32 witnesses cover precision loss and intermediate and simultaneous overflow.
- Anonymous temporary clone passed `OMP_NUM_THREADS=1 make check`, all three strict Python modes and byte-exact SHA256SUMS regeneration. Clone removed.
- Optimised C11 and ASan+UBSan each had 0 differing bits in 1,041,426,432 comparisons across scalar, AVX2 and AVX-512F, including all 512 and 65,536 words.
- The suite killed 100% of injected faults, covering 59/59 Python (53 evidence and 6 algorithm faults) and 21/21 compiled kernel mutations. Both builds also rejected 13/13 malformed streams.
- Fresh-clone medians over 7 CPU-time trials in ns/input follow in scalar, AVX2, AVX-512F order.
- K17 graphs measured 558.701, 156.097 (3.58×), 81.177 (6.88×).
- Sets of length 34 measured 36.673, 11.079 (3.31×), 5.818 (6.30×).
- aletheia audit-check PASS locally and in the clone with 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks and 0 safety findings.
