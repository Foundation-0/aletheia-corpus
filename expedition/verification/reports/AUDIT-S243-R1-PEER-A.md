# Static audit of the S243 bundle: Lean 4.36.0 proofs and exact-ℚ verifier

## Scope and limits

I read all the files: 8 `.lean` files, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `verify_strike0.py` and `STRIKE0_RECEIPT.md`. I did not modify anything.

**I could not execute anything.** This session had no shell tool, so I did not run `lake build`, `lake env lean VerifyAxioms.lean`, or the three `python3 -I` runs. Every claim about compilation, warnings or axiom output in the receipt (`STRIKE0_RECEIPT.md:5-7`, `:111-114`) is unverified by me. To check them, run:

```
lake build && lake env lean VerifyAxioms.lean
python3 -I -B verify_strike0.py
```

The checks I did do by hand were:
- the mathematics, by recomputing the key values;
- the theorem statements, checked against what the receipt says they prove.

---

## VERDICT: `CONDITIONAL_PASS`

The Lean code looks sound from reading it, and the exact-ℚ numbers all check out. The problem is the receipt: in three places it claims more than the Lean theorems prove. Promotion should wait until that wording is fixed.

## SEVERITY_COUNTS (C/H/M/L): **0 / 3 / 5 / 7**

---

## Criterion 1: Lean constructive integrity and non-vacuity

**Banned constructs (static).** I found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `macro`, `elab`, `instance`, `@[…]`, `set_option`, `#eval`, `Classical.*` or `ofReduceBool` in the Lean code. Those words appear only in comments. `lake-manifest.json:3` has `"packages": []`, so there is no Mathlib.

**`#print axioms` coverage.** `VerifyAxioms.lean:17-91` prints 13+9+14+6+6+17 = 65 theorems. That matches every theorem named in the receipt ledger (`STRIKE0_RECEIPT.md:28-105`). Helper lemmas such as `qle_trans`, `ofInt_add`, `Ser7.ext` and `cheb_step` are not printed directly, but their axioms show up through the theorems that use them.

**Theorem statements.** The core results are genuine and stated with the right strength:
- `niven_chebyshev_finiteness` and `galois_descent_iff_1_2_3_4_6` (`GaloisDescent.lean:238`, `:334`). `ExactChebOrder` has the correct, non-weakened form: lowest terms, q>0, M≥1, minimal k. This is a correct constructive proof of Niven's theorem in Chebyshev form.
- `odd_ring_poly_identity` and `schur_poly_identity` hold for all M in any `CRing` (`PolyIdentity.lean:508`, `:590`).

The overreach findings are below.

### Findings

**H1: The headline "S_N ∈ M(ℚ) ⇔ N ∈ {2,4,6,8,12}" is not proved in Lean.**
- **Receipt claims:** `STRIKE0_RECEIPT.md:16` and `GaloisDescent.lean:7-9`, `:381-383` and `:394-398` describe it as proved.
- **What Lean proves:** only `HasRationalChebOrder M ↔ M ∈ {1,2,3,4,6}`.
- **The missing step:** the link "S_{2M} is rational ⇔ 2cos(2π/M) ∈ ℚ" is never formalised.
- **"Strict descent" is a proxy:** `strict_galois_descent_iff_8_or_12` (`GaloisDescent.lean:399`) uses `HasRationalChebOrder (2*M)` to stand in for "A_N is rational". After the rewrite it is pure arithmetic on natural numbers.
- **The bridge theorem assumes its key step:** `schur_entry_s1_rational_forces_2_3_4_6` (`:425-432`) takes `ExactChebOrder` of the reduced value of x as a hypothesis (`hord_raw`). The formula s₁ = −8/((M+1)(2−x)) appears only in the docstring.
- **Is the maths right?** Yes. I checked s₁ = −8/7, −4/5, −2/3, −2/3 for N = 12, 8, 6, 4, and −2/3 − (2/15)√5 for N = 10.

So the result is true and supported by the finite computations, but the receipt must say the general iff is "Niven (formalised) + bridge (unformalised; checked for N ≤ 24 in Python)".

**H2: The Part C2 "coefficient-by-coefficient verification of A12(a)" is mostly algebra on inputs that already contain the answer.**
- **The displacement result is built into the input.** In `a12a_displacement_rhs_7jet` (`TaylorJet7A12.lean:309`), `p.c5 := p5a + F*intPmu`, so the α⁶ "result" in the paper's formula (paper.tex:567) is just that input carried through.
- **The cancellation conjunct is trivial.** The second conjunct of `a12a_ell_tangent_and_unshifted_cancel_7jet` (`:377-380`) is literally −x + x = 0.
- **The inverse speed is supplied, not derived.** `vInv := ⟨0,1,0,0,0,Pmu,E3,E4⟩` is given as input in `:261`, `:308` and `:351`. The theorem `a12a_inv_speed_7jet` does connect it to `invSqrt16`, but the downstream theorems don't use that theorem.
- **No calculus is formalised.** `s`, `intPmu` and `chi` are free integers; there is no integration or ODE.
- **Where the real check is:** the Python Picard-iteration ODE check (`verify_strike0.py:557-658`) is the actual verification of A12(a). The receipt (`:19`, `:100-104`) should credit Python for that and describe the Lean part as "jet algebra under a supplied ansatz".

**H3: The Euler π²/8 sandwich in Lean is an abstract lemma that cannot be applied to the real values.**
- **What it is:** `euler_odd_basel_sandwich_from_sum_rule` (`SteklovEnvelope.lean:639`) takes `cotSq`, `cscSq` and `invThetaSq` as arbitrary `QRat` functions. The sum rule `hsum` is a hypothesis; it is not derived from `all_even_n_sum_rule_and_eigenvalues`.
- **Why it can't be applied:** the actual values are irrational (for example csc²(π/8) = 4 + 2√2). So no rational instance of the hypotheses can be the real cot², csc² or θ⁻² values.
- **What is missing:** neither π²/8 nor any limit appears anywhere.
- **Fix:** the receipt (`:17`, `:80`) should call this "Cauchy–Basel limit" result an order lemma on finite sums, not the limit itself.

**M1: The all-even-N sum rule has no concrete instance.**
- `all_even_n_sum_rule_and_eigenvalues` (`PolyIdentity.lean:868`) is correct and genuinely general. However, it holds trivially in the zero ring, and no nonvacuity theorem instantiates it in a non-trivial ring such as ℤ[ζ₁₂].
- `nonvacuity_poly_identity` (`:1031`) only evaluates polynomials over Int.
- The identification M·g_j = csc²(πd/N) appears only in the docstring.
- There is no `M ≥ 1` hypothesis even though the receipt says "M ≥ 1". This is harmless (M = 0 makes the conclusion trivial), but it is inconsistent.

**M2: The concrete couplings are hand-entered data, not derived.**
- The values `cg2`…`cg12` and `cg10` (`ConcreteRings.lean:101-296`) are typed in by hand. Lean does not prove that they equal csc²(πd/N)/M or that they satisfy the hypothesis `hg` of A1.6.
- I checked them by hand and they are correct: csc²15° = 8+4√3, csc²18° = 6+2√5, csc²22.5° = 4+2√2, and so on. But their origin rests on trust.

**M3: `by_cases` at `AquariusA2.lean:105` and `:245`.**
- In Lean 4 core, `by_cases` expands under `open Classical`. Int has its own decidable-equality instance, which should take priority, so it should be choice-free. This depends on which instance Lean picks, and I could not confirm it without running `#print axioms`.
- Recommendation: replace it with `Int.decEq … with | isTrue | isFalse`, as the rest of the codebase already does.

## Criterion 2: Mathematical exactness

Everything I recomputed checks out:
- **Odd-d sum rule.** Σ_{odd d} csc²(πd/N) = (N²−1)/3 − ((N/2)²−1)/3 = N²/4.
- **N = 12 Schur row.** s₀ = (2·36+36+1)/21 = 109/21. The row is [109, −24, −8, −6, −8, −24]/21 = [109/21, −8/7, −8/21, −2/7, −8/21, −8/7].
- **N = 12 eigenvalues.** 13/7, 33/7, 45/7 and 7 match (2m+1)(2M+1−2m)/(M+1). The integer eigenvectors (`ConcreteRings.lean:268`) check out; for example 109−70 = 39.
- **Smaller rings.** N = 4, 6 and 8 rows and eigenvalues all match the formula.
- **Why N = 10 fails.** 2cos(2π/5) = (√5−1)/2 is irrational. In the cleared S₁₀ row, entry 1 is (−100, −20); the √5 part, −20, is non-zero (`ConcreteRings.lean:305-307`). That is correct.
- **Archimedes bounds are exact endpoints.** 2/(22/7)² = 49/242 and 2/(223/71)² = 10082/49729. They bracket 2/π² ≈ 0.20264 inside [0.20248, 0.20274], so they are tight and non-vacuous.
- **Steklov sandwich.** 1+t/3 ≤ t/s ≤ 3/(3−t) follows correctly from the sin² bracket; the lower bound needs t ≤ 9/2, and the hypothesis t < 3 covers that.
- **Schur symbol bound.** The numerator identity M² + M + (M−2m)² is correct, and so is the bound 1/(2M) ≤ diff < 1/M.
- **A2 counterexample and repair.** The counterexample at u=1, w=0 is correct but trivial, since the factor w kills the tangency term. The repair by continuity, using (u_n, w_n) = ((n²−1)/n², 1/n), is a genuine Archimedean argument.
- **7-jet algebra.** (16+8X+6X²+5X³)² = 256(1+X+X²+X³) mod X⁴ is correct. The quartic term −k₄q₂³ first appears at α⁷ and the cubic term −k₃q₂² at α⁵, both correct.

**L1:** The Riesz/π result treats π_Q as any rational in [223/71, 22/7]. Nothing ties it to the real π. That is acceptable but should be stated.

**L2:** The paper being audited (paper.tex:183, 565-569, 758) is not in the bundle, so I could not check that the A2 and A12 statements quote it faithfully.

## Criterion 3: The Python verifier

**Exactness.** The script uses only `Fraction` and `int`. There is no `float`, `math.sin`, `math.pi` or bare `assert`. The self-audit at `:823-836` is real; it spells the banned names as `"fl"+"oat"` so the check doesn't flag itself.

**The 9 R5 must-fail controls.** All nine run through the real verifier code and fail on a genuine check. None is an early range rejection or a self-raised error.

| Control | How it fails | Assessment |
|---|---|---|
| R5-1 | Perturbs g₁ in the real ring, fails `SUM_RULE_MISMATCH` | Genuine |
| R5-2 | Perturbs only the *target* (N²/4 + 1) | Tests the comparator only, weaker (**L3**) |
| R5-3 | Real N = 10 cyclotomic computation | Genuine |
| R5-4 | Perturbs only the target vector | Tests the comparator only (**L3**) |
| R5-5 | Coefficient 2/5 at t = 1/4: lower bound 1.1 > ratio ≈ 1.084 | Genuine |
| R5-6a, R5-6b | Real boundary points; real counterexample f₀ | Genuine |
| R5-7a | Cubic term k₃ = 1 enters at dp[5] through a real Picard solve | Genuine, but the error code `A12_ALPHA6_MISMATCH` is raised on dp[5] (**L4**, naming) |
| R5-7b | Factor 2 on the α⁶ coefficient | Genuine |

**L5: Tautologies and stale docstrings.**
- `verify_strike0.py:493` checks u + w² == 1 right after setting u := 1 − w².
- `:695` checks χ = −2P₀, which holds by definition.
- The docstrings at `:17` and `:712` say "Seven" controls, but there are 9.

**M4: Python's banned-token list is incomplete.** The list at `:898-906` omits `unsafe`, `implemented_by`, `extern`, `opaque`, `macro` and `elab`. My grep found none of these in the Lean files, so this is a gap in the guard, not an actual exploit. Also, the "65 theorems" count gate (`:958`) can be satisfied without checking *which* theorems were printed.

## Criterion 4: Novelty and public hygiene

**M5: The novelty tags are somewhat inflated.**
- Part A2/B1 is tagged "`N2` candidate" (`STRIKE0_RECEIPT.md:16`). Given H1, it is Niven's theorem plus finite checks, so it is N1 at most. The "pending literature check" caveat is honest.
- Prior art for the csc² sums and Niven is credited properly.

**L6: Internal tracking IDs appear in public files.**
- `Track S243` and `STRIKE-0` (`verify_strike0.py:1`)
- `Law-4` and `SOP-23` (`STRIKE0_RECEIPT.md:11`, `:18`)
- `track-s243-…` (`:3`)
- `Directive II ("Portal x/pi")` (`SteklovEnvelope.lean:3`)
- R5 codes

No raw unix home paths were found.

**L7: Licence and attribution gaps.**
- There is no LICENSE file.
- `aquariuslab/aquarius` is cited by `paper.tex` line numbers only, with no URL, version or commit, and no note of its licence.
- The "clean-room" claim is asserted but not documented.
- `VerifyAxioms.lean:3` says it covers "EVERY exported theorem". Strictly, it covers only the 65 ledger theorems.

---

## What must change before promotion

1. Restate H1, H2 and H3 in the receipt and in the Lean docstrings so they match what the theorems actually prove.
2. Add a non-trivial instance of A1.6 (M1), and replace the `by_cases` uses (M3).
3. Run `lake build`, `VerifyAxioms`, and the 3× `python3 -I` parity runs, and attach the output, since this audit could not.
4. Remove the internal IDs and add licence and attribution details for the prior-art repo.

**PROMOTE_TO_F0_AND_UPSTREAM: NO**
