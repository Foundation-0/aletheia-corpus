# Finite-field matrix moments and cycle-code collisions

- [PR 23](https://github.com/Foundation-0/gfq-codes/pull/23) is open on `feat/exact-cohen-lenstra-fq-cycle-collisions`. Signed-off commit `129d36d5b8b7d19357842eadc831d43a3e50e10e` adds 12 files, 2,159 lines and zero deletions.
- The ordinary, symmetric and alternating grids cover q = 2, 3, 5, 7, 134217689 and n = 0…7. Exact mass, Sur and Hom checks passed for 120 laws. Independent elimination covered 308,449 matrices.
- At q = 5, n = 6, targets k = 3, 4 give Sur means 30457050624/30517578125 and 3776674277376/3814697265625.
- Corresponding Hom means are 1952640663749/30517578125 and 4270023941211001/3814697265625.
- P(r ≥ 3) = 623416498118569/931322574615478515625. P(r ≥ 4) = 992648482181/116415321826934814453125. P(r = 4) = 24816199849056/2910383045673370361328125.
- Corank 3 contributes 927631932712898789376/931322574615478515625 to the k = 3 mean. Corank 4 contributes 184337114833973477376/186264514923095703125 to k = 4.
- Seed-zero SplitMix64 gave [75961,23809,230,0,0,0,0] in 100,000 draws. Both estimates were zero. Independent miss probabilities are approximately 0.935252382 and 0.999999147.
- At q = 134217689, n = 7, k = 3 the exact defect 1 − (1−q⁻⁷)(1−q⁻⁶)(1−q⁻⁵) ≈ 2.29589×10⁻⁴¹ vanishes on binary64 subtraction. The zero-matrix mass q⁻⁴⁹ underflows.
- Binary sector collisions at ranks 2, 3, 4 use (vertices, edges) = (10,11), (13,15), (12,15). All 2,048 / 32,768 / 32,768 subsets per graph gave 43 / 87 / 55 reachable sector classes. MacWilliams checks passed.
- A fixed weight-preserving output permutation matches amplitudes at every angle. Sector equality forces equal degree lists. Degree-two edge counts 1/0, 1/0, 2/3 distinguish the graphs. Three separate bouquets with different degrees match only unrestricted rows.
- Over F₃ and F₅ unrestricted Hamming and complete rows agree under increasing orientations. Reversing one triangle edge preserves Hamming and separates complete rows.
- Grouping by output weight separates both kinds at all three ranks. The weight-five coefficient difference in sector four is (2q−5)(q−1)(q−2)² at ranks 2,3 and (11−2q)(q−1)(q−2)² at rank 4, nonzero for every field size q > 2.
- All 109 connected single-edge mutations were rejected, including 36 preserving triangle count. Zero false collisions on this set.
- Strict C11 -O3 checked 29,932,748 assignments at 268.18 M/s for enumeration and 88.18 M/s including comparison. ASan/UBSan passed. C exhausts binary and rank 2–3 ternary cases. Python factors the larger cases and C checks separating coefficients.
- Three isolated Python modes and both C builds agreed byte for byte. JSON SHA-256 `7b4357f8a3384518a7cc3154b98b2323c395dd44ddd7114f0cecf37820f4fd21`.
- Lean 4.36.0, Init only. Moments 36 + Fibres 29 = 65 theorems, all [] axioms. Both named leanchecker --fresh replays exited 0. Peak child RSS 193,932 KiB.
- Formal scope covers the ordinary recurrence, witnesses, packed binary identities and non-isomorphism. The incidence interpretation and field-size argument are mathematical derivations. Structured laws and Hom are computational checks. No priority or class-group claim.
- All 22 repository tests, pinned hashes and both verifiers on 15 certificate files passed. One CI snapshot at 03:20:57 UTC on 13 December showed two passed and two pending (3.10 and 3.14), exit 8. No polling.
