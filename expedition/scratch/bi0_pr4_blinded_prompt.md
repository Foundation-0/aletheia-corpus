You are an independent read-only mathematical, formal-verification, systems, and release-hygiene auditor inspecting a pull-request snapshot of a self-contained certificate package.

You have ONLY the `read_file` tool (no shell/bash tool). Issue PARALLEL `read_file` calls in batches to inspect ALL 12 files listed below completely without skipping or truncating any section:

Batch 1 (parallel `read_file`):
1. `.github/workflows/sleep-consolidation-ci.yml` (39 lines)
2. `studies/sleep-consolidation-operators/README.md` (102 lines)
3. `studies/sleep-consolidation-operators/certificate.json` (105 lines)
4. `studies/sleep-consolidation-operators/check.sh` (97 lines)
5. `studies/sleep-consolidation-operators/.gitignore` (6 lines)
6. `studies/sleep-consolidation-operators/lean/lakefile.toml` (9 lines)
7. `studies/sleep-consolidation-operators/lean/lake-manifest.json` (1 line)
8. `studies/sleep-consolidation-operators/lean/lean-toolchain` (1 line)

Batch 2 (parallel `read_file`):
9. `studies/sleep-consolidation-operators/lean/VerifyAxioms.lean` (108 lines)
10. `studies/sleep-consolidation-operators/python/verify_sleep_consolidation.py` (329 lines)
11. `studies/sleep-consolidation-operators/src/sleep_consolidation_cert.c` (515 lines)

Batch 3 (parallel `read_file`, 4 slices so zero lines are truncated):
12a. `studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` lines 1-460
12b. `studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` lines 461-920
12c. `studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` lines 921-1380
12d. `studies/sleep-consolidation-operators/lean/SleepConsolidation.lean` lines 1381-1807

Audit ALL 12 files adversarially across these four dimensions, citing exact `file:line` references for every finding, nit, or confirmed check:

1. **Mathematical & Lean 4 Soundness:**
   - Check every definition and theorem in `SleepConsolidation.lean` and `VerifyAxioms.lean` for vacuous premises, missing or redundant hypotheses, tautological conclusions, hidden `sorry`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`macro` escapes, or unverified declarations omitted from `VerifyAxioms.lean`.
   - Verify exact alignment between `README.md` prose claims and the actual Lean theorem statements — specifically scrutinize:
     - Family 1 (protected-subspace downscaling vs uniform shrinkage and missing-tag counterexample),
     - Family 2 (anti-Hebbian unlearning, full outer products including self-couplings, the open `1/2 < p/q < 2` REM overdose window, `p/q >= 2` collapse and `p/q = n/c` generalization, and the Hopfield energy gap `E(s) - E(v)`),
     - Family 3 (nested `1 : r : r^2` phase gating, zero crosstalk, diagonal Gram matrix, even-`r` zero mean/orthogonality, and pulsatile clearance bound `L = pd/(q-p)` vs linear drift),
     - Family 4 (Woodbury–Tikhonov push-through spectral equivalence with `a = n/t`, `phi_{t,n}(lambda) = (1+t)lambda / (1 + (t/n)lambda)` fixed points/monotonicity/ratio compression, and the `lambda >= k*a` vs `k*lambda <= a` ridge crossover at `a = n/t` — check matrix/operator assumptions, invertibility/positive-semidefiniteness hypotheses, finite-dimension constraints, and whether the Lean theorem proves the exact claimed matrix push-through or only scalar/special cases).

2. **Python, C11, CI Workflow & Certificate Consistency:**
   - Cross-check all numbers, formulas, rational identities, witness vectors/matrices, and bounds across `certificate.json`, `python/verify_sleep_consolidation.py`, `src/sleep_consolidation_cert.c`, `README.md`, and `SleepConsolidation.lean`.
   - Verify Python exact-arithmetic discipline: zero floating-point operations in the exact verification/certificate path, zero bare `assert` statements (R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`), and whether `check.sh` and `.github/workflows/sleep-consolidation-ci.yml` actually enforce everything claimed.
   - Audit the mutation-test suite (`112/112` across 28 sites): are all 112 mutants genuinely distinct, reachable, and testing independent invariants (or are there trivial/duplicate/short-circuited mutants)?
   - Inspect `src/sleep_consolidation_cert.c` for signed-integer overflow/UB risks, C11 strictness (`-std=c11 -Wall -Wextra -Werror -pedantic`), exactness vs `--bench` separation, and exact JSON formatting parity with Python.

3. **Prior-Art Attribution & Scope Honesty:**
   - Check that prior art (including `arXiv:2612.07754` and classical biological/Hopfield/neuroscience references) is accurately attributed as prior art rather than claimed as novel discovery.
   - Check for any overclaiming of biological calibration or empirical language-model / neural-network benchmark wins inside a formal finite-algebraic certificate package.

4. **Public Release Hygiene:**
   - Scan all 12 files for any leaked internal tracking IDs (e.g., `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx` internal ticket markers), local host paths (`/home/`, `/Users/`, `/mnt/`, `/root/`, `/tmp/`), automated assistant or developer tool names, or secrets/tokens.

Output a structured Markdown audit report with:
- Overall Verdict: exactly one of `PASS`, `PASS_WITH_NITS`, or `FAIL`
- Summary of Blockers (if any) and Non-Blocking Nits (with `file:line`)
- Detailed findings for Sections 1, 2, 3, and 4
- Explicit confirmation of all 12 files read (and whether any slice was truncated).
