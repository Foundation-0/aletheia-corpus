You are conducting an independent, adversarial, read-only technical audit of a formal-verification and exact-computation study staged in the current working directory.

Inspect all files under `studies/caelis-sleep-resolvent/` and `.github/workflows/verify-caelis-sleep-resolvent.yml` directly (read-only; do not write files in the snapshot).

Audit rigorously for defects across five dimensions:

1. **Formal Lean 4.36.0 soundness, non-vacuity, and claim alignment** (`studies/caelis-sleep-resolvent/lean/CaelisSleepResolvent.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`):
   - Check for vacuous or trivially satisfied theorem hypotheses, mis-stated formulas, sign errors, degenerate edge cases, hidden axioms, `sorry`, `native_decide`, `unsafe`, `partial`, or unchecked public theorems missing from `VerifyAxioms.lean`.
   - Check whether the concrete integer witnesses genuinely satisfy the hypotheses of the general theorems and agree with `certificate.json`.
   - Check whether every claim in `README.md` strictly matches what is actually proved in Lean versus verified in Python/C11.

2. **Exact Python verifier & 88-mutant suite** (`studies/caelis-sleep-resolvent/python/verify_caelis_sleep_resolvent.py`):
   - Check for floating-point leakage, bare `assert`s, shared-code tautologies between primary and cross-check oracles (Faddeev–LeVerrier vs Gauss–Jordan; Hamilton quaternion Cayley vs 4x4 orthogonal matrix Cayley).
   - Check all 88 mutants (`1..88`): are there any duplicate/identical mutants, dead-code mutants, or trivially broken syntax/runtime errors masquerading as mathematical kills? Are pre/post restored controls genuine?

3. **Strict ISO C11 implementation & BigInt safety** (`studies/caelis-sleep-resolvent/src/caelis_sleep_resolvent_cert.c`):
   - Check for any undefined behaviour (signed integer overflow, shift UB, strict aliasing, stack/buffer bounds, 512-bit BigInt overflow on intermediate products or denominators, division by zero, uninitialised reads) or non-standard C11 extensions.
   - Check whether the C11 benchmark (`--bench`) actually evaluates honest comparable work (`faddeev4_wt_nrem_f64` vs `gauss4_wt_nrem_f64`) without dead-code elimination or unfair shortcuts.

4. **Verification harness & CI workflow** (`studies/caelis-sleep-resolvent/check.sh`, `.github/workflows/verify-caelis-sleep-resolvent.yml`):
   - Check whether `check.sh` truly verifies all five stages without silent bypasses (`set -euo pipefail`, axiom-set parsing, `leanchecker --fresh`, byte-identical JSON diff, ASan/UBSan flags, hygiene checks).
   - Check whether the GitHub Actions workflow runs `check.sh` cleanly on `ubuntu-24.04` with pinned actions and valid Lean 4.36.0 installation (and no missing tool/path assumptions such as `leanchecker` PATH or `flock`).

5. **Scope, attribution, and publication hygiene** (`README.md`, `certificate.json`, all files):
   - Check for overclaimed asymptotics (e.g., fixed small-d vs arbitrary-d complexity), overclaimed universality, leaked local machine paths, or missing attribution to prior art (`arXiv:2611.22070`, `arXiv:2612.07754`, Pimentel et al. 2016, Raccuglia et al. 2019).

Do NOT soften findings. Report every genuine defect with exact `file:line` references.

Format your final report concisely:
- `VERDICT: PASS` | `PASS_WITH_NITS` | `FAIL`
- `BLOCKERS:` (list each with `file:line`, concrete defect, minimal fix; write `None` if zero)
- `NITS:` (list each with `file:line`, concise suggestion; write `None` if zero)
- `CHECKS_SUMMARY:` (1 short line per dimension 1-5)
