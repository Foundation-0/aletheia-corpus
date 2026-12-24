# Verge prestress stability · 12 December 2026

[PR 14](https://github.com/Foundation-0/verge/pull/14) · `feat/multicell-prestress-stability`
Commit `87ae25aef47837d9fb3f269256b89e73e1041c3f` · one commit against main.

- At k = 39/4 the F3 alternating (12,13) displacement has energy −1784/15. The primitive cell passes. All six two-cell mechanisms have positive stress energy, yet the full inertia is (30,0,3).
- The two-cell quotient uses total parity. At the same stiffness, rectangular 2×1×1 and 2×2×1 also pass. The 2×2×2 form has inertia (138,0,3).
- The two-cell critical stiffness is irrational, (6325 + 25√89065)/1392 ≈ 9.903692495825. The alternating phase attains the all-phase bound for this F3 geometry.
- Cyclic three misses that phase and drops to 1.304695939014 (rounded), the unique positive sextic root in docs/F3.md. Cyclic four and layered four recover the two-cell threshold.
- Strict unstable/stable brackets have denominator 2^40. Numerators are [10889225057077,10889225057078] for two and four, [1434528355657,1434528355658] for three.
- Of 500 distinct balanced lattices, 468 passed the single-cell test. Doubling exposed 131/468 false releases (131/500 overall).
- The compiler blocked 189 and released 311 with 0/500 false-stable results on the tested sectors. Independent NumPy checks agreed on 9,000/9,000 inertia tuples.
- Exact scan median 18.63 ms and nearest-rank p95 26.66 ms on one i9-11900H CPU thread. Includes 17 tangent forms and one mechanism check. Excludes cell construction and the oracle.
- Two rational long-wave probes were chosen after exploring this grid. Other wavelengths remain unchecked for general lattices. Dense fill and integer growth limit scale.
- Existing and new suites passed in `-I -B`, `-I -O -B` and `-I -B -W error` with deterministic parity. Fresh Lean verification and physics sanitizers passed.
- Source `aletheia audit-check --safety-scan` passed with zero secrets, host paths, caches or bare asserts. CPU only, WEIGHTS=0. Largest measured local verification job peaked at 700 MiB.
- [GitHub CI](https://github.com/Foundation-0/verge/actions/runs/49011480607) passed, including the new three-mode certificates and 500-case eigensolver cross-check.
