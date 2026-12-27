# Pure-Math Round 2 — Independent Proof Audit, General-q Lift & Lean 4 Drafting (Continuants, Franel Valuations, Polygonal Screening & Laver Inverse Limit)

## Scope (STRICTLY `./deliverable/` ONLY — DO NOT read `../raw/`!)
Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_conjectures_laver/deliverable/` (specifically `conjecture_strike/` and `laver_audit/`). **DO NOT invoke `lake build` or `lean` yet** (GPU compute is active on this machine; keep strictly lightweight CPU Python stdlib + pure proof analysis!).

Read:
- `deliverable/FINDINGS.md`
- `deliverable/conjecture_strike/PROOFS.md`
- `deliverable/conjecture_strike/Continuants.lean`
- `deliverable/conjecture_strike/verify_conjecture_results.py`
- `deliverable/laver_audit/AUDIT.md`
- `deliverable/laver_audit/verify_laver.py`

## Your Mission (Deep Pure-Math Verification, Generalization & Lean 4 Proof Polish)
1. **Audit & Strengthen Proof 1 (`FC #12502` — Continuant Period & Even-Subsequence Formula):**
   - Independently check EVERY algebraic step of the reflection identity and the two neighboring equations proving least period `∈ {N, 2N}` and even-subsequence period `N/2` iff `8 | N` else `N` (and the general integer-slope theorem!).
   - Inspect `conjecture_strike/Continuants.lean` line-by-line for Mathlib4 compatibility, missing imports/tactics, `sorry`, or edge cases (`N = 1`, `N = 2`, `N = 4`, `N = 8`), and polish it into a rock-solid Lean 4 file ready for immediate compilation once GPU is free.
2. **Audit & LIFT Proof 2 (`FC #12529` — Exact 2-adic & Odd-Prime Franel Valuation Theorems):**
   - Independently verify:
     - (a) The odd-prime theorem (`n = p^q - 1`, even `r >= 2` -> `ν_p(F(r)) = q + ν_p(r - 1)`). Check EVERY edge case (`p = 3`, `q = 1`, `r = 2`, `p | (r - 1)`, `p^2 | (r - 1)`) both algebraically and via independent Python exact-`int` oracle!
     - (b) The 2-adic theorem (`n = 2^q - 1`, `ν_2(F(2u+1) - F(2v+1)) = 3q - 2 + ν_2(u - v)` and `ν_2(F(2^m + 1)) = min(n, 3q + m - 3)` with the `+2` resonance jump to `n + 2` at `m = n - 3q + 3`!).
     - **(c) BREAKTHROUGH CHALLENGE:** Round 1 proved the 2-adic formula for `5 <= q <= 20` via a finite-difference certificate. **Can you lift this to an UNCONDITIONAL symbolic proof for ALL `q >= 5`** (by analyzing the exact 2-adic valuation of the elementary symmetric / power-sum expansion of `binom(2^q - 1, k)^r` and showing why the higher finite-difference terms ALWAYS have strictly larger 2-adic valuation for EVERY `q >= 5`)?! If yes, write out the complete rigorous proof AND independently stress-test it with exact `int` arithmetic (and `q = 2, 3, 4` boundary cases to explain WHY `q >= 5` is sharp!).
     - Draft a clean standalone Lean 4 proof file `conjecture_strike/FranelValuations.lean` for the clean algebraic core (especially the odd-prime tail theorem and/or general-`q` 2-adic lemma!) ready for compilation.
3. **Audit Proof 3 (`FC #9678` — Optimal Polygonal Screening Sizes 40 and 25):**
   - Independently verify BOTH the upper-bound covering sets (40 for `m=5`, 25 for `m=7`) AND the lower-bound disjoint gap families proving exact optimality (`40` and `25` cannot be reduced by 1!) via a zero-shared-code exact integer checker!
   - Check if any pair was missed or misclassified among the `67` and `52` surviving pairs.
4. **Audit Proof 4 (Laver Inverse Limit Reconstruction `laver_audit/`):**
   - Independently audit the maximal-mask partition lemma, number-sort idempotent coding, and addition/multiplication definability in `AUDIT.md` and `verify_laver.py`.
   - Specifically verify Round 1's model-theoretic subtlety: why dense countable elementary substructures prevent naive first-order separation from the full inverse limit `lim A_m` (vs true second-order isomorphism requiring full `2`-adic completeness / all coherent binary masks!).
5. **Deliverable & Seal:**
   - Write `./ROUND2_MATH_AUDIT_AND_LIFT.md` (with `<=38`-line executive summary at top) covering:
     - Exact verdict (`CONFIRMED` / `LIFTED TO ALL q>=5` / `REPAIRED` / `REFUTED`) on all 4 results
     - Any newly discovered edge cases, tightened theorems, or errors caught in Round 1
     - Clean updated `conjecture_strike/Continuants.lean` and `conjecture_strike/FranelValuations.lean` (tagged `uncompiled_source` until `lake build` runs)
     - Independent Python oracle verification output across all 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical SHA-256 (`0` `__pycache__`, `0` bare `assert`s, `0` em-dashes, `0` `/home/` paths).
