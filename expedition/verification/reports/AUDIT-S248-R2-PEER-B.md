All 13 files read in full (including the truncated tail of `HarderNarasimhanPolygon.lean`, lines 1422–1473). Static audit complete; no execution performed per harness policy.

# Round-2 Blinded Static Audit Report

**Scope note:** Read-only audit of the 13 bundle files via static reading only. Shell execution (`lake build`, `lake env lean VerifyAxioms.lean`, `python3 -I` runs, AST mutation suite) was intentionally unavailable in this harness; per instructions this is recorded as a scope limitation and is **not** counted as a bundle defect. All findings below are from full-text inspection.

**VERDICT: PASS**

**SEVERITY_COUNTS (C/H/M/L): 0 / 0 / 0 / 0**

## Findings

**None.**

## Criterion-by-criterion basis

1. **Lean 4.36.0 Constructive Integrity & Non-Vacuity — PASS.**
   - Zero occurrences of `sorry`/`admit`/`axiom` declarations/`native_decide`/`unsafe`/`implemented_by`/`extern`/`opaque`/`partial`/`macro`/`elab`/`Classical.choice`/`Lean.ofReduceBool`/`Lean.trustCompiler` in code; the only appearances are datatype constructors (`axSorrySentinel`, `axReduceBool`, `axTrustCompiler`), string literals (`"sorryAx"`, `"Classical.choice"`, …), and doc comments. `lake-manifest.json` has `"packages": []`; only intra-bundle `import RatQ` etc. `lean-toolchain` is exactly `leanprover/lean4:v4.36.0`.
   - `VerifyAxioms.lean` lists exactly 212 `#print axioms` targets; manual count matches 73 (RatQ) + 30 (BoltzmannLumpability) + 62 (HarderNarasimhanPolygon) + 47 (MetaObserverShield) = 212, all non-private theorems, no duplicates.
   - Prior findings closed: `polymatroid_fibring_identity`/`polymatroid_fibring_drop_le` genuinely use `IsSubmodular` via `condMutualInfo_nonneg` and `rank_absorb`, with concrete `fibWitness` / `fibWitness_defect_one` (`I_h = 1`); `nonVacuousStmt_sound` concludes `List.Pairwise (· ≠ ·)`; `dup_premise_always_rejected` covers any duplicate position (`pre ++ e :: post`, `e ∈ post`); `BoltzmannGraph` scope docstring (`BoltzmannLumpability.lean:489-498`) accurately describes general rational `Q[q]` weights and the Markov-kernel precondition; `MetaObserverShield` header (lines 6-10) honestly scopes the module as caller-supplied metadata with no `.olean` inspection, and `r7_syntactic_scope` explicitly documents R7's syntactic scope.

2. **Mathematical Exactness & Law-4 Honesty — PASS.** RatQ field + Ruffini (`eval_sub_eq_mul_quotLinear`) + root-count rigidity (`poly_eval_zero_of_roots`); Kemeny-Snell intertwining, semigroup/shadow, detailed-balance preservation, all-β rigidity at `2*maxCost+1` samples, and the 3-state `1/36` step-2 leak witness all present and non-vacuous. HN cleared-denominator slope order, greedy (`hnBuild`/`bestNextAux`) with uniqueness (`hn_filtration_unique`) and Python-side Andrew-hull cross-check all present. Receipt tags only N0/N1 (Kemeny-Snell 1960, Harder-Narasimhan 1975, Bost, Grayson 1984, Fujishige 2005, GGMT 2023, factor theorem); zero N2 claims; the only commit string is a schema fixture (`0123…4567` in `valid_verdict_packet`), not a verification claim.

3. **Python Verifier & R5 Suite — PASS.** `ast_hygiene_metrics` dynamically counts `ast.Assert`/`ast.Div`/`ast.FloorDiv`/float/complex/disallowed imports (all required zero); no bare `assert` in either `.py`. `validate_fca_verdict_json` rejects duplicate keys (`object_pairs_hook`), `NaN`/`Infinity` (`parse_constant`), unknown top-level/sub keys, non-40-hex commits, and unbacked `faithful` verdicts (null `axioms`/`reviewer`/statements, `pending`/`not-run` tool version). All 30 R5 controls call exported validators with exact refusal codes and no wrapper masking; `2*max_cost+1` sample threshold is checked before the fresh-`q` loop (`verify_boltzmann_hn_shield.py:288-299`); hardened comment/string-stripping lexer, forbidden-token scan, primed-name axiom regex `'(\S+)'` with regression test, and `GATE_MANIFEST` gate-injection all present.

4. **Public Hygiene & Licensing — PASS.** Clean MIT `LICENSE`; accurate `ATTRIBUTION.md`; zero `/home/`, `/Users/`, `/root/`, `$HOME` strings; no internal tracking IDs or model/vendor names; `SPDX-License-Identifier: MIT` header on every `.lean`, `.py`, `.toml`, `.md` file (`lean-toolchain`/`lake-manifest.json`/`LICENSE` are extension-exempt and documented as such).

**PROMOTE_TO_F0_AND_UPSTREAM: YES**
