# Adversarial Confirmation Audit — `s243_r3_audit` Bundle

**Scope:** blinded, read-only audit of all 17 files in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/s243_r3_audit/`. Note on method: shell execution was policy-denied in this environment, so SHA-256 manifest re-hashing, `lake build`, and live Python execution could not be re-run; all file-content, count, cross-reference, and mathematical checks below were performed by direct full reads of every file plus exact integer/rational recomputation.

## VERDICT: **CONDITIONAL_PASS**

## SEVERITY_COUNTS: Critical 0 / High 0 / Medium 1 / Low 2

## Findings

1. **[Medium] Internal tracking/taxonomy tags in a release file** — `VERIFICATION_RECEIPT.md` §1 classifies every component with internal scope tags **`N0` / `N1` / `N2`** ("classified conservatively as `N1`… No component claims `N2`", repeated in the per-part table, lines ~24–31). These are internal workflow/grading labels, which criterion 1 flags as release-blocking hygiene. Everything else named in the files (`aquariuslab/aquarius`, `leanprover/lean4:v4.36.0`, `lake`, `python3`) is required disclosure (upstream attribution / pinned toolchain), not a leak.

2. **[Low] Unverifiable receipt claims (environmental, not file defects)** — `VERIFICATION_RECEIPT.md` §4 SHA-256 manifest (16 hashes) and the "`lake build` RC=0 (16 jobs)" claim could not be independently recomputed in this read-only sandbox (no shell). Internal consistency of all other receipt claims was verified (see below).

3. **[Low] No other hygiene leaks found** — no raw `[REDACTED_SECRET:unix_home_path]` paths, usernames, machine names, or environment leaks in any of the 17 files; LICENSE is a complete MIT text; ATTRIBUTION.md contains upstream repo URL (`https://github.com/aquariuslab/aquarius`), commit `689d62f`, Zenodo DOIs `10.5281/zenodo.24660792` / `10.5281/zenodo.24620018`, the CC BY 4.0 license-text link, full bibliographic references (Niven 1956, Archimedes/Heath 1897, Euler E41, Cauchy 1821), and `paper.tex` line locators (`:183`, `:565-570`, `:690`, `:758`). Filenames and all cross-references (README links, `SchurSteklov.lean` imports, `lakefile.toml` globs, `VerifyAxioms.lean` imports) are consistent.

## Criterion-by-criterion results

**1. Public-Release Hygiene** — CONDITIONAL (finding 1 only).

**2. Lean Constructive Integrity** — PASS:
- `lean-toolchain` = exactly `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []`; all Lean imports are internal `SchurSteklov.*` only.
- Full read of all 7 Lean files: zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `Classical`, `ofReduceBool`, `trustCompiler`, `by_cases`, `noncomputable`, `#eval` in code (only in docstrings, which the scanner strips).
- `VerifyAxioms.lean` `#print axioms` count per module: PolyIdentity 66, ConcreteRings 27, GaloisDescent 28, SteklovEnvelope 31, AquariusA2 10, TaylorJet7A12 68 = **230**, each name matching a `theorem` in its module; receipt's per-module axiom split 21/17/28, 2/2/23, 3/4/21, 1/2/28, 0/2/8, 14/17/37 sums to 41/44/145 = 230, internally consistent.
- Headline signatures are non-vacuous: explicit `hM : 1 ≤ M`, `hone_ne_zero`, torsion-free hypotheses on the iff theorems; `IsRationalInRing` is the standard `b·x = a·1` definition; all-even-N claims are universal over M, not finite-case.

**3. Mathematical Exactness** — PASS (all recomputed exactly):
- Schur diagonal `S_0 = (2M²+6M+1)/(3(M+1))` for M=1..8 gives `3/2, 7/3, 37/12, 19/5, 9/2, 109/21, 47/8, 59/9` — matching receipt rows for N=2,4,6,8,12.
- N=12: circulant `21·S12 = [109,-24,-8,-6,-8,-24]` has exact eigenvalues `39, 99, 135, 147, 135, 99` (matching `ring_n12_schur_eigenbasis`), row sum 39; `S12 = [109/21, -8/7, -8/21, -2/7, -8/21, -8/7]` ✓. N=10 obstruction `6+2√5` = `csc²(π/10)` ✓.
- `49/242 = 2/(22/7)²` ✓; `10082/49729 = 2/(223/71)²` ✓; `piSqOver8Lo = 49729/40328 = (223/71)²/8` ✓; `piSqOver8Hi = 121/98 = (22/7)²/8` ✓, so the odd-Basel bracket `(223/71)²/8 < π²/8 < (22/7)²/8` is arithmetically exact.
- Steklov sandwich chain verified symbolically for t∈(0,3): `t(1−t/3+2t²/45) ≤ 3t/(3+t)` ⟹ `1+t/3 ≤ t/s ≤ 1+t/(3−t)` ✓.
- A12 forcing `F = 3·5 + (−2)·11 = −7` ✓.
- Tested-N lists consistent: README/receipt "N ∈ {2,…,24}", "M = 1..20" match `verify_schur_steklov.py` (`tested_Ns`, `range(1,21)`); docstring scope boundaries (algebraic vs analytic, rational π_Q) are stated honestly.

**4. Python Verifier & Controls** — PASS: both scripts use only `fractions.Fraction`/`int`, no `math` import, no bare `assert` (AST-self-checked); all 10 negative controls map 1-to-1 to the receipt's distinct error codes; banned-token list has exactly 19 patterns including `#eval`, `Classical`, `Std`/`Lake`/`Mathlib` imports; test suite covers M=1, N=2, K=1, t/s endpoints, exact sandwich endpoints, and every mocked Lean-runner refusal branch.

**5. Receipt/README consistency** — PASS (modulo finding 2): theorem counts, axiom split table, control names/codes, and file manifest all match actual file contents.

## PUBLIC_RELEASE_READY: **NO** — conditional on removing/renaming the internal `N0`/`N1`/`N2` scope tags in `VERIFICATION_RECEIPT.md` (finding 1); all mathematical, constructive-integrity, and verifier criteria pass.
