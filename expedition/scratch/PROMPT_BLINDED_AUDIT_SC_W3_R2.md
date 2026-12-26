You are an independent, adversarial mathematical and software verifier performing a strict read-only audit of the self-contained committed study directory (`studies/hollow-involution-mixed-discriminant/`).

Inspect ALL 14 tracked files in the study directory (confirm via `git status` and `git ls-files` that the release snapshot is clean and add-only):
- `README.md`
- `STUDY.md`
- `certificate.json`
- `check.sh`
- `.gitignore`
- `python/verify_hollow_mixed_disc.py`
- `python/run_mutation_suite.py`
- `python/stage1_cpu_probes.py`
- `src/hollow_mixed_disc_cert.c`
- `lean/lean-toolchain`
- `lean/lakefile.toml`
- `lean/lake-manifest.json`
- `lean/HollowMixedDisc/Basic.lean`
- `lean/VerifyAxioms.lean`

Audit every file rigorously across these six axes:
1. **Lean 4.36.0 Mathematical Soundness, Anti-Vacuity & Accurate Coverage Claims:**
   - Check that `HollowMixedDisc/Basic.lean` is truly Pure-`Init` (zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical`, zero opaque cheats, zero trailing whitespace).
   - Check for vacuous theorems or misstated premises/conclusions.
   - Check whether `VerifyAxioms.lean` covers ALL public `theorem` declarations in `HollowMixedDisc/Basic.lean` with zero omissions and zero duplicates, and verify fresh kernel replay via `leanchecker --fresh` if available.
   - Verify that `STUDY.md` and `README.md` accurately state the exact Lean premises (e.g. tight-frame premise for spectral reflection, nonzero-transport condition for `eigen_reflection`, exact artifact-by-artifact coverage separating universal Lean proofs from Python/C11 exhaustive enumerations and upstream cited theorems).
2. **Strict ISO C11 Safety, Overflow Bounds & Dynamic Output Integrity:**
   - Audit every `int64_t` operation in `src/hollow_mixed_disc_cert.c` for worst-case magnitude and signed-overflow safety (including `i64_abs` and CLI integer parsing).
   - Verify zero non-standard extensions (`__int128`, VLAs, GNU statement expressions) and strict ISO C11 conformance.
   - Verify that EVERY mathematical field emitted in JSON (including pooled determinant, squared congruence determinants, FWHT/Pythagorean $\sigma_{\min}^2$, headline quantities, scale constants, counts, and residuals) is genuinely computed from verified structures (zero hardcoded mathematical outputs).
3. **Exact-Q Python & Mutation Suite Integrity:**
   - Audit `python/verify_hollow_mixed_disc.py` and `python/run_mutation_suite.py`: confirm zero floats in proof paths, zero bare `assert` statements, zero hardcoded mathematical JSON fields, strict byte-for-byte `--verify`, and verify that all 16 inline mutants inject faults into live verification functions and all 20 source mutants check invariant-specific `ValueError` diagnostics (not arbitrary nonzero exits).
4. **Stage-1 CPU Empirical Probes (`python/stage1_cpu_probes.py`):**
   - Independently verify the exact integer-cost FWHT greedy implementation (deterministic tie-breaking free of floating-point roundoff) and exact rational nonsingularity rates, and verify that `STUDY.md` reports the bimodal FWHT nonsingular rates and Gram eigendecomposition costs honestly.
   - Independently verify the closed-form $n=2$ formulas, the sample-by-sample spectrum-matched commuting null (confirming only $\Gamma - M$ vanishes while coupled $\log D_2 - M$ does not), the 100-seed stability sweep, average-rank Spearman tie handling, input validation, and outward-rounded residual bounds including direct hollowness.
5. **Cross-Artifact Consistency & Mathematical Precision:**
   - Verify exact numerical agreement across `certificate.json`, `STUDY.md`, `README.md`, `python/verify_hollow_mixed_disc.py`, `src/hollow_mixed_disc_cert.c`, `python/stage1_cpu_probes.py`, and `lean/HollowMixedDisc/Basic.lean`.
   - Check every mathematical statement in `STUDY.md` and `README.md` for rigor (including $\lambda_{\min}(A) + \lambda_{\max}(A) \neq 0$, exact GTZ/Evko/icosahedral quantifiers and both icosahedral spectral classes, $S \succ 0$ congruence domain, integer congruence matrix terminology, and coupled vs uncoupled Bethe blowup).
6. **Release Script (`check.sh`) & Public Hygiene:**
   - Audit `check.sh`: confirm fail-closed behavior by default when `lake` or `leanchecker` is missing, explicit `--allow-partial` mode that never prints `ALL CHECKS PASSED.`, `-fno-sanitize-recover=all` with empty sanitizer stderr enforcement, exact public theorem-set comparison with duplicate rejection, and safe lockfile scoping.
   - Verify honest attribution to `1337isnot1337/solved-conjectures` (`#1586`, `#1702`, `#1707`), zero leaked absolute local filesystem paths, zero internal tracking codes, and clean git status.

Do NOT modify any files. Return a structured report with:
- Exact findings grouped by severity (`CRITICAL`, `MAJOR`, `MINOR`, `NIT`) with exact `file:line` references and concrete remediation steps for each finding.
- Verification summary of each of the 6 axes.
- Final verdict: `PASS`, `PASS_WITH_NITS`, or `FAIL`.
