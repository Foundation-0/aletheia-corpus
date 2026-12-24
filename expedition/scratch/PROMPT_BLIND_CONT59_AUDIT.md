# Independent Read-Only Adversarial Audit

You are conducting an independent, read-only adversarial audit of a 12-file formal and computational verification study located in your current working directory.

**Tool constraint:** You have ONLY `read_file` enabled (no shell/bash, no file writes). To stay fast and within turn and time limits, issue **parallel `read_file` calls** (6-8 files or line-slices per turn) so you inspect all 12 files thoroughly. For the three larger files, read them in explicit line-range slices (~650 lines per call) so nothing is truncated.

## Exact File Inventory in Working Directory (12 files)
1. `.github/workflows/verify-caelis-sleep-resolvent.yml` (61 lines)
2. `studies/caelis-sleep-resolvent/README.md` (55 lines)
3. `studies/caelis-sleep-resolvent/certificate.json` (1 line, 1676 bytes)
4. `studies/caelis-sleep-resolvent/check.sh` (310 lines)
5. `studies/caelis-sleep-resolvent/.gitignore` (7 lines)
6. `studies/caelis-sleep-resolvent/lean/lean-toolchain` (1 line)
7. `studies/caelis-sleep-resolvent/lean/lakefile.toml` (9 lines)
8. `studies/caelis-sleep-resolvent/lean/lake-manifest.json` (6 lines)
9. `studies/caelis-sleep-resolvent/lean/VerifyAxioms.lean` (358 lines)
10. `studies/caelis-sleep-resolvent/python/verify_caelis_sleep_resolvent.py` (1085 lines)
11. `studies/caelis-sleep-resolvent/src/caelis_sleep_resolvent_cert.c` (2735 lines)
12. `studies/caelis-sleep-resolvent/lean/CaelisSleepResolvent.lean` (4507 lines)

Do NOT take README claims, comments, or summary numbers at face value. Verify every claim directly against the source code and look adversarially for subtle flaws, vacuity, unsoundness, circularity, undefined behavior, or hygiene leaks.

## Required Audit Areas

### 1. Lean 4 Mathematical Soundness, Non-Vacuity & Axiom Hygiene
- Inspect `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`: confirm Pure-`Init` Lean `4.36.0` with zero external packages/Mathlib.
- Inspect `CaelisSleepResolvent.lean` and `VerifyAxioms.lean` thoroughly:
  - Check for ANY `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or hidden classical/non-constructive axioms.
  - Verify the theorem/declaration coverage claims (e.g., 234 public theorems, 357 declarations checked in `VerifyAxioms.lean`, 594 axiom-free constants if referenced in `check.sh`/`README.md`): do the actual files match the claims, or are any public theorems omitted from `VerifyAxioms.lean`?
  - Adversarially inspect theorem statements for **vacuity or degenerate encodings** (contradictory hypotheses, trivial conclusions, missing positivity/non-zero guards, accidental `0 = 0` simplifications, weak definitions that don't actually formalize the prose claim):
    - Resolvent scaling / parameter identity: `(H + a I_d)^{-1} = (1/a)(I_d + (1/a) H)^{-1} = \lambda (I_d + \lambda S)^{-1}`.
    - `d = 3` and `d = 4` Faddeev-LeVerrier characteristic polynomial / exact resolvent identities.
    - General-`d` ridge Foster leverage ceiling and `S^{d-1}` quadrature optimality.
    - `SU(2)` Schmitt identity and `4x4` rational Cayley frame-lock.

### 2. Exact Python Verification (`verify_caelis_sleep_resolvent.py`)
- Verify pure exact integer/rational arithmetic (`int`, `fractions.Fraction`): zero `float`, zero floating-point math/library dependencies, zero bare `assert` statements (must use explicit fail-closed exceptions that survive `-O`).
- Check whether tests genuinely verify mathematical identities from independent definitions (no tautologies or hardcoded expected results) and whether `certificate.json` is genuinely computed rather than copied.
- Check compatibility with isolated strict execution modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### 3. Strict ISO C11 Verifier (`caelis_sleep_resolvent_cert.c`)
- Verify strict ISO C11 compliance: zero `__int128` / `unsigned __int128`, zero GNU/compiler extensions, valid standard headers.
- Audit integer/bignum/rational arithmetic for signed overflow, shift UB, division-by-zero, buffer overruns, uninitialized reads, memory leaks, or silent truncation.
- Verify genuine computation (not hardcoded JSON strings) producing byte-identical `certificate.json` parity with the Python implementation.

### 4. Verification Harness (`check.sh`), Mutation Suite & CI Workflow
- Audit `check.sh`: Lean build + kernel/axiom checks, C11 compiler flags, Python 3-mode runs, byte-identical `certificate.json` parity checks, error handling (`set -euo pipefail`, temp cleanup).
- Audit the mutation suite (claimed 88/88 mutants killed, 0 survivors): inspect how mutants are constructed and executed. Are they genuine semantic mutations of Lean/Python/C mathematical logic and guards, or are there trivial/syntax-error/weak mutants or untested blind spots?
- Audit `.github/workflows/verify-caelis-sleep-resolvent.yml` for security, minimal permissions, pinned/safe actions, and faithful end-to-end execution.

### 5. Attribution, Hygiene & Prose Quality
- Verify honest novelty scope and prior-art attribution (including `arXiv:2611.22070` and `arXiv:2612.07754` and classical matrix/linear-algebra results): no overclaiming classical or prior results as newly discovered.
- Check all 12 files for any leaked internal tracking IDs, local host/user filesystem paths, secrets, or AI/tooling boilerplate mentions.
- Assess `README.md` prose clarity, precision, and restraint.

## Output Format
Return a crisp, thorough adversarial audit report with:
1. **Verdict**: exactly one of `PASS`, `PASS_WITH_NITS`, or `FAIL`.
2. **Executive Summary** (3-5 bullet points).
3. **Blockers** (list `None` if zero; otherwise cite exact `file:line`, concrete code/math flaw, and required fix).
4. **Nits / Non-Blocking Observations** (cite exact `file:line` and impact; list `None` if zero).
5. **Audit Matrix** covering all 5 areas above with exact verified counts and `file:line` evidence.
