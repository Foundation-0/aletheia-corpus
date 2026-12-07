Work strictly as ONE agent; NEVER invoke workflow/subagent tools, NEVER modify any files, and NEVER run shell/bash commands.
You are an independent adversarial mathematical and formal-verification auditor performing a strict Round-2 blinded static audit of a self-contained Lean 4.36.0 + exact-Q Python verification bundle in the current working directory.
Note: Shell execution is intentionally disabled by harness policy for read-only isolation; independent execution gates (`lake build`, `VerifyAxioms.lean`, `3x -I`, AST mutation suite) run separately in the external harness. Record the read-only scope honestly as a scope note, and do NOT classify lack of shell access itself as a High/Medium bundle defect.

Read ALL 13 files in full using parallel read calls:
- `LICENSE`, `ATTRIBUTION.md`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`
- `RatQ.lean`, `BoltzmannLumpability.lean`, `HarderNarasimhanPolygon.lean`, `MetaObserverShield.lean`, `VerifyAxioms.lean`
- `verify_boltzmann_hn_shield.py`, `test_boltzmann_hn_shield_r5.py`, `VERIFICATION_RECEIPT.md`

Audit EVERY criterion below and issue an honest verdict (`PASS`, `CONDITIONAL_PASS`, or `FAIL`) with severity counts (`Critical`, `High`, `Medium`, `Low`):
1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity:**
   - Verify ZERO `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `macro`, `elab`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or Mathlib dependencies in code (note that `AxiomId` constructors like `axSorrySentinel`, `axReduceBool`, `axTrustCompiler` are algebraic datatype constructors, not axioms).
   - Verify `VerifyAxioms.lean` covers ALL 212 non-private theorems (73 `RatQ` + 30 `BoltzmannLumpability` + 62 `HarderNarasimhanPolygon` + 47 `MetaObserverShield`) as exact sets, with no unchecked public theorems.
   - Verify closure of all prior Lean findings: `polymatroid_fibring_identity` and `polymatroid_fibring_drop_le` are genuinely non-tautological over `RatPolymatroid` using `IsSubmodular` and `condMutualInfo_nonneg` (with `coveragePolymatroid` / `fibWitness` concrete `I_h = 1` witness); `nonVacuousStmt_sound` preserves R6 `NoDup`; `dup_premise_always_rejected` covers any duplicate position; `BoltzmannGraph` scope is accurately documented; unused `hc` removed; `MetaObserverShield` is honestly scoped as an abstract algebraic model over caller-supplied metadata (not inspecting `.olean` binaries), with `r7_syntactic_scope` explicitly clarifying R7.
2. **Mathematical Exactness & Law-4 Prior-Art Honesty:**
   - Check `RatQ` field + `Q[X]` Ruffini root-count rigidity, `BoltzmannLumpability` Kemeny-Snell + semigroup + detailed balance + all-beta `2*maxCost+1` rigidity + 3-state `1/36` obstruction witness, `HarderNarasimhanPolygon` cleared-denominator slope order + greedy/Andrew equivalence + uniqueness + `RatPolymatroid` fibring, and `MetaObserverShield` tier lattice + `isDeclSafe` + non-vacuity guard.
   - Verify honest `N0`/`N1` tags citing Kemeny-Snell (1960), Harder-Narasimhan (1975), Bost, Grayson (1984), Fujishige (2005), Gowers-Green-Manners-Tao (2023), with zero `N2` claims and zero unverified external repository commit/hash claims.
3. **Python Verifier (`verify_boltzmann_hn_shield.py`) & R5 Suite (`test_boltzmann_hn_shield_r5.py`) Rigor:**
   - Verify exact `Fraction`/`int` arithmetic (`ast.Assert == 0`, `ast.Div == 0`, `ast.FloorDiv == 0`, `float_consts == 0`, computed dynamically by `ast_hygiene_metrics`), zero bare `assert`s.
   - Verify `validate_fca_verdict_json` rejects duplicate keys, `NaN`/`Infinity`, unknown top-level and sub-keys, bad commits, and unbacked `faithful` verdicts (`axioms: null`, empty `reviewer`, `pending` tool version, null statements).
   - Verify all 30 R5 must-fail controls call real exported validators (no test-local error wrapper masks, schema-valid JSON baselines for JSON controls, `2*max_cost+1` threshold checked before `new_qs` loop), hardened Lean lexer/forbidden-token scan, exact live axiom set matching (including primed theorem names), and `GATE_MANIFEST` gate-injection tests.
4. **Public Hygiene & Licensing:**
   - Verify ZERO raw unix home paths (`/home/`, `/Users/`, `/root/`), ZERO `$HOME` paths, ZERO internal tracking IDs (in filenames or contents), ZERO internal tool names, ZERO model/vendor names, clean MIT `LICENSE`, accurate `ATTRIBUTION.md`, and `SPDX-License-Identifier: MIT` headers across all `.lean`, `.py`, `.toml`, and `.md` files.

Output a structured Markdown audit report with: `VERDICT`, `SEVERITY_COUNTS (C/H/M/L)`, numbered findings (or explicit `None` if clean) with exact `file:line` citations, and a final `PROMOTE_TO_F0_AND_UPSTREAM: YES/NO` line.
