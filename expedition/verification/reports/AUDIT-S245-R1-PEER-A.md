# Audit Report: S245 Kähler–Schur / CholeskyDD / PTKrein Bundle

**Scope and limitation.** I read all 7 `.lean` files, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify_strike2.py` and `STRIKE2_RECEIPT.md`. I modified no files. This session had only read and search tools, no shell. So I could **not** run `lake build`, `lake env lean VerifyAxioms.lean`, the Python oracle, or the SHA-256 check. Every runtime claim in the receipt (14/14 jobs, 46/46 axioms, 3,186 ms, 840/283/477/3 counts, the hashes) is unverified by me. The findings below come from reading the source and checking the maths by hand.

---

## VERDICT: `CONDITIONAL_PASS`

## SEVERITY_COUNTS (C/H/M/L): **0 / 1 / 5 / 7**

The core proofs look sound. I found no forbidden tokens, no vacuous theorem, and no missing sign guard. The problems are overclaimed novelty, two theorems whose names or docstrings claim more than they state, weak must-fail controls, scope mismatch and public hygiene.

---

## Criterion 1: Lean integrity and non-vacuity

**Clean results:**
- **Forbidden tokens:** a grep across all `.lean` files found zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical`, `ofReduceBool`, `opaque` or `partial def` in code. The only hits are in comments (`GaussInt.lean:5`, `SingularAssociator.lean:82`, `VerifyAxioms.lean:2,4`).
- **Dependencies:** `lake-manifest.json:3` has `"packages": []` and there are no Mathlib imports.
- **`RatQI`** is a `Quotient` with a constructive `rawInv` (`SingularAssociator.lean:138-141`), so it needs no choice.
- **Axiom coverage:** `VerifyAxioms.lean` prints axioms for 46 theorems, and that list covers every theorem the receipt names. `#print axioms` is transitive, so helper lemmas are covered through these.
- **Sign guards:**
  - `checkCholeskyDD` checks `0 < D_scale` and fixes D = 1 (`CholeskyDD.lean:346`).
  - `checkHermCholeskyDD` checks `0 < d` and every `D k ≥ 0` (`CholeskyDD.lean:737-739`).
  - Both soundness theorems hold for all n and r. There is no dimension cap anywhere.
- **Hypotheses I checked as present and correct:**
  - `herm_schur_psd_iff` has D ⪰ 0, d > 0, and both inverse identities (`KahlerSchur.lean:546-552`).
  - The singular congruence has D Hermitian, D⁺ Hermitian and range inclusion D·D⁺·B\* = B\* (`SingularAssociator.lean:1112-1115`). The PSD-correction part also has reflexivity (`:1162`).
  - The defect identity has reflexive D⁺ and a {1}-inverse of C′ (`:914-916`).

**Hand checks of the maths:**
- `ep2_jordan_obstruction_2d` (`PTKrein.lean:129-247`): the Cramer argument is correct. Δ ≠ 0 makes {v, w} a basis, so ηv = 0, and η² = I then gives v = 0.
- `ptkrein_schur_functor…` (`PTKrein.lean:295-335`): deriving η_D·Dadj = Dadj\*·η_D from the right inverse alone is correct.
- Witness `dark_mode_berry_leakage_witness_4x4`: I recomputed the associator as [[0, −i], [i, 0]], so Δg = 0 and ΔΩ₀₁ = −2. Dp = 0 is a valid reflexive inverse of M_DD = 0. The matrix is Hermitian.

## Criterion 2: Mathematical exactness

These items check out:
- The Lagrange SOS identity uses un-conjugated Plücker minors, and the factor 4·(NN − Re² − Im²) is consistent with Ω = 2·Im.
- The saturation "iff" is proved correctly.
- `nested_schur_eq_banachiewicz` holds with no hypotheses.
- Krein conservation, pairing, orthogonality and broken-PT null-norm, plus the all-n EP2 null-norm.
- The 2×2 PT phase diagram (unbroken, broken, EP2).
- All 8 octahedron plaquettes give 1+i; I checked the first one by hand.

## Criterion 3: Python oracle

- All matrix arithmetic uses `Fraction` (exact rationals).
- There are no bare `assert` statements; checks go through `require`, which survives `python -O`.
- Weaknesses are listed in findings 4, 9, 10 and 11.

## Criterion 4: Prior art and hygiene

See findings 1 and 6.

---

## Findings

### HIGH

**1. The N2 novelty tags are overclaimed** (`STRIKE2_RECEIPT.md:90, 92`)
- **Berry-leakage tag (`:90`):** the "Krein Berry-curvature leakage" is the classical failure of the generalized-Schur quotient formula when the range/kernel inclusion ker M_DD ⊆ ker M_CD fails.
  - For PSD M, that inclusion holds automatically. This is Albert (1969), which the receipt does not cite.
  - Carlson–Haynsworth–Markham (1974) and Tian already characterize exactly when the quotient formula holds.
  - The witness (`SingularAssociator.lean:1213-1245`) never uses the (3,1) Krein structure. Any Hermitian matrix with U ≠ 0 works.
- **PTKrein functor tag (`:92`):** the "functor" is a short block calculation; I'd tag it N1 at most.
- **Recommendation:** retag both as N1, and cite Albert (1969) and Ostrowski's quotient formula.

### MEDIUM

**2. The bound called "strictly strengthened" is not a strengthening** (`KahlerSchur.lean:680-692`; `STRIKE2_RECEIPT.md:40`)
- The theorem proves Ω_S² + Ω_L² ≤ 4d²·det g_A.
- Because d·Ω_A = Ω_S + Ω_L, the standard bound gives (Ω_S + Ω_L)² ≤ 4d²·det g_A.
- The two bounds are incomparable. The new one is strictly weaker whenever Ω_S·Ω_L > 0. The proof is valid; the description is wrong.

**3. `al_biruni_octahedron_chern_one` does not formalize a Chern number** (`KahlerSchur.lean:757-770`)
- It proves 8 Gaussian-integer equalities plus ∏ = 16.
- A product of 16 is consistent with any total phase that is a multiple of 2π. The claim "c₁ = 1" (an argument sum of 8·π/4) and the plaquette orientation are not in the statement.
- Fix: rename the theorem, or formalize a winding number.

**4. The R5 must-fail controls are weaker than claimed** (`verify_strike2.py:909-968`)
- **R5-1 (`:913-919`):** the perturbed matrix `wZ4_bad` is still symmetric and diagonally dominant with a positive diagonal, so it is **PSD**. The control shows that this particular certificate fails, not that a false PSD claim is rejected.
- **R5-2 (`:937-940`):** nothing shows the perturbed matrix is non-PSD.
- **R5-3 (`:944-949`):** this one is close to a tautology. With D⁺ = 0, U = M_CD, so it just tests whether 1 ≠ 0. It never calls the associator verifier.
- Only R5-4, R5-5 and R5-6 reject genuinely false inputs.

**5. The Q(i) scope is narrower than the receipt says** (`STRIKE2_RECEIPT.md:45-49`)
- `singular_herm_schur_congruence` and `…psd_and_dark_correction` (`SingularAssociator.lean:1112, 1159`) are stated over `GMat`, i.e. Z[i], and need an *integral* D⁺. Moore–Penrose inverses of integer matrices are generally not integral.
- `RatQI` is used only through the generic `StarCommRing` theorems. No PSD notion is defined over Q(i), and no theorem is instantiated at `RatQI`.

**6. Public hygiene and licensing gaps**
- Internal tracking IDs appear in `STRIKE2_RECEIPT.md:1` (`track-s245-…`), `STRIKE2_RECEIPT.md:109` and `verify_strike2.py:4` ("Track S245").
- `STRIKE2_RECEIPT.md:109` also leaks the internal directory layout (`$HOME/Projects/expedition/…`). There are no raw `/home/` paths.
- The bundle has no LICENSE file, no SPDX headers and no author attribution.
- The hygiene scan only checks `.lean` files for `/home/` (`verify_strike2.py:1002`), so the receipt and the Python file are never scanned.

### LOW

**7. Axiom-audit coverage is overstated.**
- `VerifyAxioms.lean:2` says "EVERY exported theorem", but it lists 46 of many more.
- The `SimpleStarField RatQI` instance (`SingularAssociator.lean:387`) is not printed.

**8. The Python axiom parser can undercount.**
- It accepts ≥ 45 matches rather than exactly 46 (`verify_strike2.py:1042`).
- The regex ignores Lean's "does not depend on any axioms" output, so the receipt's "46/46" may not match what the parser counts.
- Soundness is unaffected: any `sorryAx` would still be caught.

**9. "Zero floats" is not literally true.** Timing code uses float values (`verify_strike2.py:747, 756`). The arithmetic itself is exact.

**10. Scratch code was left in, and one claim is unchecked.**
- Comments such as "Wait: compute…" and unused `eta_k` / `V_k` variables remain (`verify_strike2.py:532-564`).
- The "(3,1) signature" claim needs V_k2 to be invertible, and that is never checked. (Its determinant is −1/2, so the claim is true.)

**11. Some checks are construct-then-verify, and one name is misleading.**
- `bareiss_exact_ldlt_int` is a rational LDLᵀ with cleared denominators, not a fraction-free Bareiss elimination (`:671-707`).
- The n=16/24 tests build Z = LLᵀ + R_dd with R_dd diagonally dominant by construction, so they pass by construction. The `d_scale = 16` variable there only scales R; the check runs with scale 1 (`:730-746`).

**12. Some hypotheses are unused or redundant.**
- `_hk` in `ep2_metric_dark_mode_noncongruence` (`PTKrein.lean:488`): at κ = 0 the "dark mode" is degenerate.
- `_hInvL` (`PTKrein.lean:300`) and `_hD` (`KahlerSchur.lean:441`).
- `hG` is redundant with `hBlockPSD` (`KahlerSchur.lean:685`), and `hD` with the Boolean check (`CholeskyDD.lean:350`).

**13. "PSD" is only defined over integer test vectors.**
- `IsHermPSD` and `quadFormInt` quantify over Z[i]ⁿ and Zⁿ only (`GaussInt.lean:554`, `CholeskyDD.lean:23`). Extending to real or complex PSD by homogeneity and density is true but not formalized.
- No Lean witness exercises `singular_schur_associator_closed_form` with U ≠ 0.

---

## Required before promotion
1. Reproduce `lake build` and `VerifyAxioms` independently; I could not run them here.
2. Fix finding 1 (retag as N1 and add the citations).
3. Fix findings 2 and 3 (correct the theorem names and docstrings).
4. Replace R5-1 and R5-3 with controls on genuinely non-PSD inputs that call the real verifier.
5. Strip the internal tracking IDs and paths, and add a LICENSE file.

**PROMOTE_TO_F0_AND_UPSTREAM: NO**
