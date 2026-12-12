# Wave 3J · gravity #33 · 11 December 2026

**Local fix verified** on `fix/pr33-exact-rational-envelope` in `astra-w3j-gravity-pr33-fix`.
Commit `474fd4947bdd27f7da3d9efcc7600abaacc82aa6` directly follows `0e4a574fad216780d594db81d335c71e6a6ecffc`.
Clean worktree. No pushes, PRs, Lean/Lake builds, GPU or paid APIs.

## Defect and correction

- UGC 731, d = 1, σ = 0, δ = 1.626995. Truth ≈ (32.77873220837122, 73.85891289722250), observation (34.40572720, 72.23191790).
- Both errors fit δ. Original M ≈ 1.6269859474652094 fell below the printed 1.627005 cutoff, falsely rejecting Wave. The old calculator itself retained Wave.
- With the outward halo ceiling, M ∈ [1.626985947463, 1.626985947464] exceeds the new 1.626985940 cutoff. Both hypotheses survive.
- UGC 731 lower margin 3.2539, zero-bias σ < 0.6931, zero-noise δ < 1.6269, wider-map σ < 0.0218 km/s.
- NGC 1003 example cutoffs are 0.2793 above and 0.2397 below, with ≥94.68% power. Strict comparisons retain equality.

## Acceptance evidence

- Fraction/integer enclosures, prefix and chord feasibility, Δ₁₃ = 4(a+b)L and the weighted-variance identity checked.
- Per sweep, 102 eligible galaxies, 31,823 pairs per pair test, 481,743 triples. Design passes (0,0,18,322), stress all zero. All archived rankings matched.
- Four stress witnesses, 16 overlap classifications, 20 contact checks. All 24 archived gas-ratio cells fail 5%. FITS quadrature remains numerical.
- GCC C11 -O3 -Wall -Wextra -Werror and ASan/UBSan passed. Sanitizer build used -fno-inline to limit compiler memory.
- Both readers rejected 69/69 certificate mutations and 27/27 additional temporary producer variants at the expected checks.
- Python 3.14.8 -I -B, -I -O -B, -I -B -W error and 3.12.16 -B -O gave identical full replay stdout. Peak final replay RSS <35 MiB per process.
- Replay SHA-256 `70805060dda1194718535b12ed88681ebb05455e17490898930d25ce6ea58e4d`.
- Export SHA-256 `41e89140e9385c968a9f3f171362512cb7aafab36f78f8bd3b32593206f0ea5a`.
- Zero bare assertions in seven changed Python files. Negative ceiling control failed as intended in all three modes.
- All 34 existing unit tests, Python workflow checks and root verifiers passed. All 22 original dossier hashes passed before editing and all 104 final manifest entries passed.
- Five JSON archives, data and protocol locks unchanged. No listed IDs in changed file contents. Four inherited Astra credits remain in untouched files, including the hash-pinned lock.
- Scientific scope remains conditional on calibration and the model. No new observation, discovery or priority claim. Await PI review.
