# Matroid greedy and intersection certificates

[Foundation-0/combinatorial-matroid-greedy-certs](https://github.com/Foundation-0/combinatorial-matroid-greedy-certs) · public · main · Apache-2.0
Commit `a28daddca9261894195a822047323e60fedcd778` verified by a fresh public clone.

- 335 records cover 47 matroids, 235 greedy cases, 2 dualities, 9 intersections, 6 obstructions and 36 minors.
- All 6,577 restriction ranks, 4,133,177 ordered submodular pairs and 13,715 circuit eliminations passed.
- Rado–Edmonds held for 12,049,425 orders and 3,685 exact basis evaluations. The hereditary counterexample scores 3 versus 4.
- Eight two-matroid gaps were zero, with rainbow trees of sizes 3 and 4. Three partition matroids gave 1 < 2 over all 81 assignments.
- U₂,₄ had 0/256 binary and 384/6,561 ternary realizations, plus a rational witness.
- F₇ has seven binary lines. Determinant −2 forces characteristic two for F₇ and its dual. All 36 one-element minors have totally unimodular witnesses.
- Non-Pappus forces a ninth line over every field. Binary32 rounds the second pivot from 1/8192 to zero, dropping rank from 2 to 1.
- 35 tests passed per Python mode, 105 executions total. All 128 source mutants were killed. All 1,023 corrupted certificate streams and 20 invalid native streams were rejected.
- Strict C11 and sanitizer checks passed. Each dispatched self-test ran 17,368 checks, the scalar-only build 7,504.
- Zero differing bits across 79,256 rank and basis comparisons on scalar, AVX2, AVX-512F and auto.
- At 32 elements per instance and batch 1,024, AVX2 / AVX-512F speedups over scalar were 28.77× / 55.43× linear and 3.44× / 6.66× graphic.
- Single-thread peak process RSS was 142,308 KiB for a clean build and check, 16,728 KiB for Python replay. OMP_NUM_THREADS=1 and WEIGHTS=0.
- audit-check PASS. All 13 Python files passed all three modes. Zero leaks, caches or bare assertions. All 23 manifest entries verified. Working tree clean.
