# Round-1 Blinded Audit Report — STRIKE-5/6 Bundle (s248_audit)

## VERDICT: **CONDITIONAL_PASS**

## SEVERITY_COUNTS: Critical: 0 | High: 0 | Medium: 0 | Low: 4

---

## 1. Lean 4.36.0 Constructive Integrity & Non-Vacuity — PASS

- **Toolchain/manifest:** `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []`; `lakefile.toml` declares only the five local libs. No Mathlib anywhere (`import` lines are only `import RatQ` in the three dependent files and the four imports in `VerifyAxioms.lean`).
- **Forbidden constructs:** No `sorry`, `admit`, `axiom` declaration, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical.choice`, `Lean.ofReduceBool`, or `Lean.trustCompiler` in any `.lean` file. In `MetaObserverShield.lean` (lines 14–22, 33–39, 132–138), identifiers like `AxiomId.sorryAx`, `Classical.choice`, `Lean.ofReduceBool` appear only as **datatype constructors and string literals inside the audit model** — correctly distinguished from real axioms, exactly as the audit brief requires.
- **VerifyAxioms coverage:** `VerifyAxioms.lean` contains exactly 92 `#print axioms` lines (RatQ 20 + BoltzmannLumpability 25 + HarderNarasimhanPolygon 17 + MetaObserverShield 30), matching the receipt's claim of "92 audited exported theorems" and its per-module table counts. No claimed theorem is missing.
- **Vacuity scan:** All major signatures carry real, satisfiable hypotheses (`IsMarkovKernel`, `NoDup qs` + `2*maxCost+1 ≤ qs.length`, `IsHNFiltration`, `h : x ≠ 0`, etc.). `boltzmann_lumpability_all_beta` is non-vacuous (witnessed by Python Part A3). `witness3_not_lumpable` / `witness3_p2_obstruction` derive contradictions from concrete `decide`-checked entries. `false_premise_no_certified_claim` correctly proves `CertifiedClaim α (fun _ => False) Q → False`. No `False → P` or `x = x` degeneracies found.

## 2. Mathematical Exactness — PASS

- **RatQ.lean:** Constructive `Q` via `Quotient` over `Frac` with positive-denominator invariant; `mul_inv_cancel`/`div_mul_cancel` proved from `Frac.inv_mul_eq_one`; `finSum_comm` (Fubini) and `finSum_fiber` proved by induction; `eval_sub_eq_mul_quotLinear` is a genuine constructive Ruffini factor theorem; `poly_eval_zero_of_roots` is a correct induction on `d` using `mul_eq_zero` and the factor theorem. Sound.
- **BoltzmannLumpability.lean:** `intertwiner_iff_kemeny_snell`, `lumpability_semigroup` (`P^k V = V P̄^k` by induction on `k`), `lumpability_shadow_evolution`, `lumped_detailed_balance`, `lumped_boltzmann_equilibrium`, and `boltzmann_lumpability_all_beta` (degree `≤ 2*C_max` discrepancy polynomial + root-count rigidity with `2*C_max+1` distinct `q`) all check out. Witness arithmetic matches the receipt: step-2 leak `2/9 = 8/36` vs `1/4 = 9/36`, defect `1/36`.
- **HarderNarasimhanPolygon.lean:** Slopes are cleared-denominator cross-products (`slopeLe`/`slopeLt` on `Int`, zero division); mediant cross-identities verified algebraically; `strictSlopesDec_subchain_strict_domination`, `hn_global_upper_envelope`, `hn_filtration_unique`, greedy `bestNextAux_spec`, `hnFiltration_isHN`/`hn_exists_unique`, and `strictly_concave_full_chain_is_unique_hn` are all coherently proved. See Finding 3 for the one overclaim.
- **MetaObserverShield.lean:** 3-tier lattice laws (`tierJoin_comm/assoc/le_iff/mono`) are exhaustive `cases` proofs; fail-closed `isDeclSafe` rejects `userImplementedBy`, `unsafe`, `externStub`, and forged `compilerCtorIdx` (all five rejection theorems present); `classifyProfile_*` characterizations and the decidable `checkNonVacuousStmt` (R4/R5/R6/R7 + satisfiability) with `nonVacuousStmt_sound` and `cut_preserves_witness_sat` are sound.

## 3. Exact-Q Python Verifier — PASS

- `verify_strike5_6.py` uses only `int`/`fractions.Fraction`; division goes through `q_div` (multiplication-based, explicit zero check); no floats, no bare `assert` (all checks via `require` with named codes).
- All **18 R5 must-fail controls** are domain-valid and hit the real checkers: R5-2 reaches `ERR_ALL_BETA_FAILED_NEW_Q` inside the all-β loop (not the later threshold check, which runs after); R5-3/R5-4 reach the actual slope/semistability checks; JSON controls exercise the real `object_pairs_hook`/`parse_constant`/40-hex paths.
- Schema validator: 13 required keys, duplicate-key rejection, `NaN`/`Infinity` rejection via `parse_constant`, 40-hex commit regex, strict subfield typing — all present and correct. Lean static scan (comment/string-stripping, `sorry`/`native_decide`/`axiom`/`Mathlib` regexes) and the live `VerifyAxioms.lean` parser (`≥90` lines, Tier0-only enforcement) are correctly wired.

## 4. Law-4 Prior-Art & Public Hygiene — CONDITIONAL (findings below)

Citations (Kemeny–Snell 1960, Harder–Narasimhan 1975, Bost/Grayson, Fujishige 2005) are present with honest N0/N1 scope boundaries and an explicit "No overclaimed N2 tag asserted" note. No `[REDACTED_SECRET:unix_home_path]` or `$HOME` paths. However, internal tracking IDs and missing licensing files are present.

---

## Numbered Findings

1. **[Low] Internal tracking IDs present.** `BoltzmannLumpability.lean:2` (`STRIKE-5A`), `HarderNarasimhanPolygon.lean:2` (`STRIKE-5B`), `MetaObserverShield.lean:2` (`STRIKE-6`), `VerifyAxioms.lean:2-6` (`STRIKE-5A/5B/6`), and `STRIKE5_6_RECEIPT.md:3` (`track-s248-boltzmann-lumpability-metashield`).
2. **[Low] No `LICENSE`, `ATTRIBUTION.md`, or SPDX headers** in any of the 10 bundle files; receipt references external repos (`formal-claims-audit`, comparator-corpus) without bundled attribution.
3. **[Low] Docstring overclaim on `polymatroid_fibring_identity`** (`HarderNarasimhanPolygon.lean:1046-1071`): the "fibring defect" is *defined* as `defect := hZ12 - hJ12`, so `dR = dBase + dCond + defect` holds by construction (a ring rearrangement given `hJ1 = hZ1`, `hJ2 = hZ2`). True and non-vacuous, but not a substantive Ruzsa-distance theorem as the docstring implies.
4. **[Low] Audit-scope notes:** `VerifyAxioms.lean` covers the 92 receipt-claimed theorems but not every auxiliary theorem in the modules (e.g. `RatQ.zero_add`, `finSum_ite_eq`, `le_refl` are unlisted); receipt SHA-256 digests and the live `lake env lean` run were not re-executed in this read-only audit (no shell execution permitted).

---

**PROMOTE_TO_F0_AND_UPSTREAM: NO** — blocked only by the Low hygiene items (strip `STRIKE*`/`track-s*` IDs, add LICENSE/ATTRIBUTION/SPDX); the mathematical and constructive content itself passes cleanly.
