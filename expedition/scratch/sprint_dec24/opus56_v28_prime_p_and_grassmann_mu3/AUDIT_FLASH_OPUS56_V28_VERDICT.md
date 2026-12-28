# AUDIT FLASH OPUS56 V28 VERDICT

## 7-Gate Audit Table

| # | Gate | Criterion | Result | Evidence |
|---|------|-----------|--------|----------|
| 1 | Lean build | `lake build --wfail` RC=0, zero warnings | PASS | 17 jobs, Build completed successfully |
| 2 | Lean hygiene | Zero sorry/admit/axiom/native_decide/unsafe/Mathlib, packages=[] | PASS | grep rc=1 on all patterns, manifest packages=[] |
| 3 | Lean axioms | `#print axioms` only [propext, Classical.choice, Quot.sound] | PASS | All 21 theorems verified via build output |
| 4 | Lean checker | `leanchecker --fresh -v PrimeModP2Lifting` RC=0 | PASS | replaying PrimeModP2Lifting with --fresh, exit=0 |
| 5 | Witness replay | Independent zero-shared-code verifier, 7/7 pass, 3 flag combos identical | PASS | witness_replay.txt: 7/7, stdout identical across -I -B / -I -O -B / -I -B -W error |
| 6 | C++ hygiene | `-Wall -Wextra -Werror` RC=0, CodeQL hazards fixed | PASS | g++ RC=0, 12 hazard patterns fixed in deliverable copy |
| 7 | Deliverable hygiene | No binaries/.lake/__pycache__/internal IDs//home paths, apros 0/0, SHA256SUMS 100% | PASS | 35 files, sha256sum -c all OK, apros gate 0/0 PASS |

## VERDICT: PASS

All 7 gates pass. The deliverable is PR-ready.

## PR-Readiness Checklist (PR #102)

- [x] Lean 4.37.1 package builds with `--wfail`, zero warnings
- [x] Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`
- [x] `leanchecker --fresh` replay RC=0
- [x] All 21 headline theorems depend only on `[propext, Classical.choice, Quot.sound]`
- [x] `packages = []` (zero external dependencies)
- [x] All 7 witness files independently verified (flattening rank <= 2, affine equation)
- [x] Witness replayer: zero shared code with C++ tool, zero bare asserts, identical stdout under 3 flag combos
- [x] C++ compiles with `-O3 -std=c++20 -Wall -Wextra -Werror`
- [x] CodeQL multiplication-widening and shift-amount hazards fixed in deliverable copy
- [x] Fixed C++ binary produces identical output to original
- [x] Deliverable contains only clean text/source/data/result files (35 files)
- [x] Zero binaries, zero `.lake/`, zero `__pycache__/`
- [x] Zero internal IDs (OPUS56/V28/V26/LOCAL*/CLOUD*/LPI-*/SOP-*/AUDIT-*) in deliverable source
- [x] Zero `/home/<user>` paths in deliverable
- [x] apros gate on README.md: 0/0 PASS (--dupes --strict)
- [x] SHA256SUMS: 35/35 OK
- [x] `reproduce.sh` present and executable
- [x] `.gitignore` covers `lean/.lake/` and `__pycache__/`
- [x] All 4 formerly open 4x4 cells resolved to exact mu = 2 with explicit witnesses
- [x] 15/15 4x4 cells resolved to mu = 2
- [x] f445/optf445 status documented (OPEN, rectangular 4x4x5 seeds)

## Notes

- The words "local" in `LICENSE.flips` (GPL v3 license text) and "DeepMind"/"google" in
  `NOTICE` (legally required CC-BY 4.0 attribution) are false positives for naive pattern
  matching. They are not internal IDs or agent/vendor names in the intended sense.
- The original `src/grcover.cpp` is untouched. All CodeQL fixes are in `deliverable/src/grcover.cpp` only.
- `/tmp/audit_v28_lean` and `/tmp/grcover_test` were deleted after verification.
