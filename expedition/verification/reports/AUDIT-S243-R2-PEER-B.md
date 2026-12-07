All 17 files have been read in full. Here is the audit report.

# Independent Static Confirmation Audit — SchurSteklov Bundle

**VERDICT:** PASS
**SEVERITY_COUNTS (C/H/M/L):** 0 / 0 / 0 / 1

Scope note: this session was read-only with no shell execution, so live-compilation, live `#print axioms` output, isolated Python runs, mutation-kill counts, and SHA-256 digests claimed in `STRIKE0_RECEIPT.md` are **unverified-in-this-audit** (per scope constraint, not counted as defects). All other claims were verified statically.

## Criterion 1 — Lean 4.36.0 Constructive Integrity & Non-Vacuity

- Toolchain/dependency hygiene: `lean-toolchain` = `leanprover/lean4:v4.36.0` (line 1); `lakefile.toml:1-7` declares only the local `SchurSteklov` lib; `lake-manifest.json:3` has `"packages": []`. All 8 `.lean` files import only `SchurSteklov.*` — zero Mathlib/Lean-compiler imports.
- Banned-construct scan (all 8 `.lean` files, comments excluded): no `sorry`, `admit`, `axiom `, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `set_option`, `Classical.`, `ofReduceBool`, `trustCompiler`, `by_cases`, `#eval`. The only `#`-command is `#print axioms` in `VerifyAxioms.lean`. Case splits use constructive `Nat.decEq`/`Int.decEq`/`Int.decLt`/`Int.decLe` (e.g. `PolyIdentity.lean:590`, `GaloisDescent.lean:247`).
- `#print axioms` coverage: I counted theorem declarations per module and matched them 1-to-1 by name against the `#print axioms` lines in `VerifyAxioms.lean`: PolyIdentity 66, ConcreteRings 27, GaloisDescent 28, SteklovEnvelope 31, AquariusA2 10, TaylorJet7A12 68 = **230/230**, exact set match, no misses or extras.
- Non-vacuity: headline theorems carry explicit non-trivial hypotheses (`hM : 1 ≤ M`, torsion-freeness, cancellation, `OddHarmonicRingData`) and each module ends in a concrete `rfl`-witnessed `nonvacuity_*` theorem (`PolyIdentity.lean:1848-1855` — I recomputed all four values: oddRingPoly 6 2 = −138, schurPoly 6 2 = 402, 6·35 = 210, 49−4 = 45, all correct; `ConcreteRings.lean:1118`, `GaloisDescent.lean:1304`, `SteklovEnvelope.lean:1159`, `AquariusA2.lean:384`, `TaylorJet7A12.lean:3104`). No tautologies or unused-parameter vacuity found in signatures.

## Criterion 2 — Mathematical Exactness & Prior-Art Honesty

- Spot-recomputed identities: `S_12` row from cleared matrix 252·S = [1308, −288, −96, −72, −96, −288] gives exactly [109/21, −8/7, −8/21, −2/7, −8/21, −8/7] (`ConcreteRings.lean:1040-1048`), matching `EXPECTED_S12` in `verify_strike0.py:381-388`. Archimedes constants check out: 223²=49729, 2·71²=10082, (223/71)²/8 = 49729/40328, (22/7)²/8 = 121/98, Riesz bounds 49/(242d²) and 10082/(49729d²) (`SteklovEnvelope.lean:395-400, 553-556`). `oddBasel_base3_exact` cross-multiplication verified: 259/225 + 107/1296 = 39971/32400 and 259/225 + 1/12 = 1111/900.
- Honest scope statements are present and accurate: README "Honest Scope Boundaries" (algebraic ring theorem vs analytic ℂ-specialization; rational π_Q vs real π), `GaloisDescent.lean:16-18`, `SteklovEnvelope.lean:1-8` (formal DiffIntRing, not PDE convergence), and N0/N1 novelty tags with full citations (URL, Zenodo DOI `10.5281/zenodo.24660792`, commit `689d62f`, CC BY 4.0 / MIT / NOASSERTION licensing, clean-room zero-vendoring statement) in `ATTRIBUTION.md:20-37`.

## Criterion 3 — Exact-Rational Python Verifier & Negative Controls

- `verify_strike0.py` uses only `fractions.Fraction`/`int` (no float/complex literals, no `math.sin`/`math.pi`); all gating goes through `require()`/`VerifyError` (never stripped by `-O`); no bare `assert` (enforced by its own AST audit). `test_strike0_r5.py` likewise uses `check()`→`TestFailure` and self-audits for bare asserts (`test_strike0_r5.py:403-411`).
- All 10 negative controls (`verify_strike0.py:946-1046`) run genuine domain-valid inputs through the real verifier functions and fail with 10 distinct named codes (SUM_RULE_MISMATCH, EIGENVALUE_MISMATCH, GALOIS_DESCENT_IRRATIONAL, SCHUR_S12_ENTRY_MISMATCH, STEKLOV_SANDWICH_VIOLATION, A2_INTERIOR_TANGENCY_FAIL, A2_U1_UNIQUENESS_FALSE, A2_POINT_OFF_BOUNDARY, A12_ALPHA5_DP_MISMATCH, A12_ALPHA6_DQ_MISMATCH) — no tautological early checks.
- `test_strike0_r5.py` thoroughly covers boundaries (M=1, N=2, K=1, t=0/t=3, exact sandwich endpoints, single-theorem audit boundary) and every refusal guard of the audit functions via mocked runners. Banned-token scanner has 18 patterns (`verify_strike0.py:895-913`), matching the receipt's "18-pattern" claim; theorem-set match is exact-set equality (`verify_strike0.py:1010-1016`).

## Criterion 4 — Public Release Hygiene & Licensing

- `LICENSE` is a complete MIT text; README/ATTRIBUTION/RECEIPT cross-link correctly with accurate prior-art URLs/DOIs/commit/licenses. No raw home paths, internal tracking IDs, audit-tool names, or model/vendor names appear in any of the 17 files.

## Defects

1. **Low** — `verify_strike0.py:895-913`: the Lean banned-token scanner's 18 patterns omit `#eval` (present in the audit's banned-construct list). No `#eval` occurs anywhere in the 8 `.lean` files (manually confirmed), so there is no integrity impact; only the scanner pattern list is incomplete relative to the stated banned set.

PUBLIC_RELEASE_READY: YES
