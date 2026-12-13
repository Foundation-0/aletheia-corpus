You are an independent, adversarial mathematical and software verifier performing a strict read-only audit of the self-contained study directory in your current working directory (`studies/hollow-involution-mixed-discriminant/`).

Inspect ALL tracked files in the study directory:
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
- `lean/HollowMixedDisc/Basic.lean`
- `lean/VerifyAxioms.lean`

Audit every file rigorously across these six axes:
1. **Lean 4.36.0 Mathematical Soundness & Anti-Vacuity:**
   - Check that `HollowMixedDisc/Basic.lean` is truly Pure-`Init` (zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical`, zero opaque cheats).
   - Check for vacuous theorems (e.g., contradictory premises, trivial `True` conclusions, misstated sign/factor/transposition, or `Witnesses` theorems that don't actually match the mathematical claims in `STUDY.md` and `certificate.json`).
   - Check whether `VerifyAxioms.lean` covers ALL public `theorem` declarations in `HollowMixedDisc/Basic.lean` (flag any omitted public theorems!).
   - Check the algebraic proof of $M^2 = I \implies \det(tI - D) = (-1)^r \det(-tI - A)$ for $r=2,3$ and the $GL_2$/$GL_3$ mixed-discriminant congruence scaling and universal parametric blowup theorems for soundness and generality.
2. **Strict ISO C11 Safety & Overflow Bounds:**
   - Audit every `int64_t` multiplication/addition/determinant in `src/hollow_mixed_disc_cert.c` for worst-case magnitude and signed-overflow safety (remember signed overflow is UB in ISO C11).
   - Verify zero non-standard extensions (`__int128`, VLAs, GNU statement expressions, etc.) and strict C11 conformance.
   - Verify that every field emitted in JSON is genuinely computed and checked (no hardcoded pass-throughs).
3. **Exact-Q Python & Mutation Suite Integrity:**
   - Audit `python/verify_hollow_mixed_disc.py` and `python/run_mutation_suite.py`: confirm zero floats in proof paths, zero bare `assert` statements, no silent exception swallowing, and that every mutant genuinely tests an essential invariant rather than syntax trivia.
4. **Stage-1 CPU Empirical Probes (`python/stage1_cpu_probes.py`):**
   - Independently verify the closed-form $n=2$ formulas used for $\beta(X)$, $M(A_1, A_2)$, and $\Gamma(A_1, A_2)$ and confirm that $\Gamma(A) - M(A) \ge 0$ with equality iff $[A_1, A_2] = 0$.
   - Independently check the claim that unpermuted Sylvester Hadamard half-splits $H_{2r}[r:, J] = H_{2r}[:r, J] \operatorname{diag}(\pm 1)$ force $\operatorname{spec}(M[S_{\mathrm{blk}}]) = -\operatorname{spec}(M[S_{\mathrm{blk}}])$ and zero lift for `blk_comp`.
   - Check for any statistical flaws, subtle bugs, seed/null issues, or overstated verdicts in `STUDY.md`.
5. **Cross-Artifact Consistency:**
   - Verify exact numerical agreement across `certificate.json`, `STUDY.md`, `README.md`, `python/verify_hollow_mixed_disc.py`, `src/hollow_mixed_disc_cert.c`, and `lean/HollowMixedDisc/Basic.lean`.
6. **Public Release & Hygiene:**
   - Verify honest attribution to `1337isnot1337/solved-conjectures` (`#1586`, `#1702`, `#1707`) with no overstated novelty claims.
   - Check for any leaked absolute local filesystem paths, internal tracking codes, stray temp files, or script bugs in `check.sh`.

Do NOT modify any files. Return a structured report with:
- Exact findings grouped by severity (`CRITICAL`, `MAJOR`, `MINOR`, `NIT`) with exact `file:line` references and concrete remediation steps for each finding.
- Verification summary of each of the 6 axes.
- Final verdict: `PASS`, `PASS_WITH_NITS`, or `FAIL`.
