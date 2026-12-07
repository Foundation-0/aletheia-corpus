I've completed a full read of every file in the manifest. Here is my adversarial audit.

## P0 — Blocking / Soundness

None found. All 78 Lean theorems are genuinely stated and `Spec.lean`/`VerifyAxioms.lean` contain zero `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`implemented_by`/`unsafe`/`Classical.choice`/`Lean.ofReduceBool`/`Lean.trustCompiler` (only a docstring mentions them). `lake-manifest.json` has `"packages": []`, and both `.lean` files import nothing but `Spec`. The exact-`Fraction` Part A/B verifiers genuinely compute and enforce their checks (mass, div, 1-Lip, gap, complementary slackness, cycle divergence, cost drop) rather than mocking them.

## P1 — Major Defects

**P1-1 — `KG_A_EXACT_Q` does not enforce the preregistered Hodge-orthogonality / Dirichlet-Pythagoras clause.**
`verify_p400.py:1001` sets `KG_A_EXACT_Q = part_a["all_zero_duality_gap"]`, which is only `all(v["duality_gap_q"] == "0" ...)` (`verify_p400.py:435`). `verify_hodge_cycle_subtraction` *computes* `hodge_pairing_q` and `dirichlet_pythagoras_exact` (`verify_p400.py:281-290`) but never `require_ok`s them, and neither is referenced in the gate. PREREGISTRATION.md:54 requires KG-A to include `<grad phi*, c> == 0` for all 4 cyclic graphs. A cyclic instance with a divergence-free but non-orthogonal cycle (pairing ≠ 0, Pythagoras false) would still yield `KG_A_EXACT_Q = True`. The test suite catches it (`test_p400.py:221-222`), but the shipped verifier gate does not.

**P1-2 — `beckmann_cycle_subtraction_strict_improvement` does not prove the claimed "sign-aligned cycle reduces L¹ cost".**
`Spec.lean:837-852` takes `hle : ∀p, |f−c| ≤ |f|` and `hex : ∃p, |f−c| < |f|` as *hypotheses*; the conclusion `beckmannCost (subOf P) < beckmannCost (flowOf P)` is then a near-direct `sumList_lt_of_le_exists_lt`. The "sign-aligned" concept (`sign(f)=sign(c)` / `b·grad τ = −1` alignment) is never formalized — the pointwise reduction is assumed, not derived. REPORT.md:52-53 and PREREGISTRATION.md:17 attribute "subtracting a sign-aligned nonzero cycle … strictly reducing L¹ cost" to this theorem, over-crediting what is actually proven.

## P2 — Minor / Polish

- **P2-1 — Theorem-partition count is wrong in REPORT.md.** REPORT.md:18-19 says "30 core sum/order lemmas" and "22 Part B"; the actual counts are 31 (Spec.lean:51-359) and 21 (Spec.lean:988-1293). Total 78 is still correct.
- **P2-2 — `loads_strict_json` misses numeric overflow.** `parse_constant` only rejects literal `NaN`/`Infinity`/`-Infinity` (`verify_p400.py:106-112`). `json.loads('{"x": 1e999}')` silently yields `{'x': inf}`, so the "strict JSON rejects non-finite floats" claim is incomplete for overflow/underflow literals.
- **P2-3 — Lean axiom auditor does no name-level 1:1 coverage check.** `audit_lean_axiom_output` (`verify_p400.py:706-745`) only checks `len(seen) == exp_n`. Both regexes also mis-capture primed names (`mul_le_mul_of_nonneg_right'` → captured without trailing `'`) due to non-greedy `(.+?)`. Harmless in practice (live lean validates names), but not a true 1:1 source parse.
- **P2-4 — `symmetric_eigenvalues` has no symmetry validation and no convergence flag** (`bbp_early_stop.py:207-275`). Asymmetric input or `max_sweeps` exhaustion silently returns possibly-wrong eigenvalues.
- **P2-5 — `beckmann_optimal_of_tight_dual` "global optimality" is relative.** It bounds only flows `F'` on which `phi` is `1`-Lipschitz per-edge-list (`Spec.lean:785-792`), not literally "all feasible flows" (REPORT.md:53).
- **P2-6 — `bbp_noise_inflation_reabsorption` proves monotone supercritical decay + sticking, not full subcritical "reabsorption".** The `theta < s` bulk-sticking regime claimed in PREREGISTRATION.md:25 is not formalized; only continuity at `theta = s` (`bbp_subcritical_sticking_boundary`) and supercritical monotonicity (`Spec.lean:1289-1300`) are proven.
- **P2-7 — No automated `results.json` / `REPORT.md` parity check exists** in `verify_p400.py`. Table 3/4.2 values currently match, but REPORT numbers are hand-transcribed and unchecked by code.
- **P2-8 — No explicit `AllIn V`, `u != v`, duplicate-edge, or reverse-pair validation** in `verify_beckmann_primal_dual`/`verify_hodge_cycle_subtraction` (`verify_p400.py:183-290`); the hardcoded specs are trusted (fail-closed only via `KeyError` on a stray endpoint).
- **P2-9 — `_require_finite_number` lets huge ints raise uncaught `OverflowError`** (`bbp_early_stop.py:43-49`): `float(10**400)` raises `OverflowError` instead of a typed `BBP_INVALID_SPECTRUM`/`BBP_NONPOSITIVE_PARAM`.
- **P2-10 — `_expect_refusal` only catches `VerificationError`/`BBPGateError`** (`verify_p400.py:823-833`); a mutated verifier raising `KeyError`/`TypeError`/`JSONDecodeError`/`OverflowError` propagates rather than reporting `R5_WRONG_REFUSAL_CODE`.

All 18 R5 controls (`verify_p400.py:836-968`) are genuine adversarial inputs hitting real verifier paths — none trivial or self-mocked. The report's clean-room / synthetic-LoRA disclosure is honest (`REPORT.md:106-108`).

## Summary

`P0: 0 | P1: 2 | P2: 10`

Verdict: **`REVISE`**
