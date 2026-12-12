# Forman discrete Morse certificates · 12 December 2026
[Public repository](https://github.com/Foundation-0/discrete-morse-theory-forman-certs) · Apache-2.0 · WEIGHTS=0
Remote main `ef364f2400ab226bf5bfcf4c4dc0590b2932e120` matched the clean local tree and anonymous clone.
Five theorem proofs cover Euler–Poincaré, acyclic matching, integral reduction, Morse inequalities and cancellation.
Fourteen JSON files include 10 certified fields on 7 spaces, with 3 successive cancellations.
Five counterexamples cover competing paths on the circle, projective torsion, a dunce hat unit, a cyclic square and binary32 rank loss.
Exhaustive census of 126 labelled complexes gave 41,025 gradients and 5,756 cyclic fields among 46,781 matchings.
All 207,024 unique flips succeeded. The 32,706 competing endpoint pairs gave 65,412 cyclic flips.
Anonymous `OMP_NUM_THREADS=1 make check` passed all 3 exact modes, byte regeneration, SHA256SUMS, C11, ASan and UBSan. Clone removed.
All injected mutations detected, 40/40 Python (34 proof edits, 6 code faults) and 9/9 native (100% each).
Scalar, AVX2 and AVX-512F agreed with the reference on 8,249,557 rows per backend with 0 differing bits across 4,096 complexes plus named fields.
Seven-trial CPU medians in microseconds follow in scalar, AVX2 and AVX-512F order, with speed-ups against scalar.
- Boundary square 21,436 / 6,943 (3.09×) / 7,060 (3.04×)
- Matching 30,587 / 9,088 (3.37×) / 8,427 (3.63×)
- Path step 54,308 / 6,312 (8.60×) / 6,535 (8.31×)
`aletheia audit-check` PASS in both trees, 35 files, 0 bare assertions, 0 warnings, 0 caches, 0 leaks and 0 safety findings.
