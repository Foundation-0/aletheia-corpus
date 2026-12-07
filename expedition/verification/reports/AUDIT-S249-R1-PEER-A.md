# Round-1 blinded audit: π-Dichotomy bundle (Lean 4.36.0 and exact-arithmetic Python)

**VERDICT: `CONDITIONAL_PASS`**

I found no mathematical errors. Every closed form, minimal polynomial, norm, moment and certificate value I recomputed by hand is correct. The Lean proofs look sound for what they literally state.

The problem is that the receipt claims more than the formal and computational evidence supports. Three High findings come from that gap: the geometry is not formalised, the Leech result is not formally proved, and most of the must-fail controls throw their own error codes. The bundle also has no licence files.

**SEVERITY_COUNTS (C/H/M/L): 0 / 3 / 5 / 9**

**Scope note:** you told me not to run shell commands, so I did not run `lake build`, `VerifyAxioms.lean` or `verify_pi_dichotomy.py`. Every "builds / RC=0 / byte-identical" claim in the receipt is unconfirmed by me. Everything below comes from reading the source.

---

## What checks out

- **Lean token scan:** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Classical`, `ofReduceBool`, `trustCompiler`, `opaque`, `partial` and `Mathlib` appear only in comments (`VerifyAxioms.lean:3,5`). `lake-manifest.json` has `"packages": []`. The `decide` and `rfl` uses are kernel-checked.
- **`#print axioms` count:** exactly 128, as claimed (53 + 39 + 23 + 11 + 2).
- **`ChebyshevObstruction.lean`:**
  - The `chebHom` recurrence, scaling, doubling and product identities are correct.
  - `niven_rat_iff` (:340) and `niven_sq_rat_iff` (:376) are correct, with coprimality guards.
  - `not_piRationalSq_of_not_dvd` (:443) handles unreduced fractions properly via `reduce_fraction`.
  - The `Z[φ]` norm obstruction (:686, :718) and the `Z[φ,√2]` reciprocal-unit obstruction (:906) are valid arguments.
  - The ordered `Z[√2]` `Pos` predicate, `pos_add` and `pos_mul` are exact, and the escape lemma is correct.
  - Witnesses: `t = −1+√2` has conjugate below −2, and `u = 3−√2` has conjugate above 4. Both correct.
- **Values I recomputed by hand, all correct:**
  - Icosahedron/dodecahedron: t² = (12+16φ)/15 with N = 80. Icosahedron packing t² = 4/5, dodecahedron packing t² = 20/9.
  - H₄: covering t² = (7+3√5)/4 with N(2+3φ) = 1. V₆₀₀ packing minimal polynomial 4t²−2t−11 with N = −11.
  - V₇₂₀: the minimal polynomial and N(w) = 151 are consistent; the constant term is 151.
  - Alcove formula t² = 2m_k²/(A⁻¹)_kk: correct for the polar vertices ω_k/m_k when roots have norm 2.
  - A_n gives Class I for n ∈ {2,3,7}; D_n gives 8/n for n ≥ 4; E₆ gives 3/2; E₇ gives 4/3; E₈ gives 2 (deep hole) and 9/4 (shallow hole).
  - S²³ moments: 1/24, 1/208, 5/5824, 1/4992, 3/53248. Scaled by L these are 46592, 5376, 960, 224, 63.
  - E[f] = 1280/L = 5/4368. The expansion of f is correct.
  - Type-3 vector (5,1²³) is in Λ₂₄(6) (sum 28 ≡ 4 mod 8) and gives t² = 3/2.
  - The deep hole (4,0²³) has 46 active minimal vectors plus 0 and (8,0²³), which is consistent with the A₁²⁴ hole.
- **The informal Leech argument is mathematically sound:** an upper bound from any point, a lower bound from the design average, rational cos² at facets, and therefore 1 < t² ≤ 3/2.
- **V₇₂₀ in Python** is the most rigorous part of the bundle. It checks dominance on all chamber rays, fully enumerates ray and pair vertices for two constraints, and checks all 720 vertices at the winning point.

---

## Findings

### High

**H1. The Lean classifications are about numbers you supply, not about geometric objects.** No polytope, root system or lattice is defined in Lean.
- Every packing and covering parameter is a hard-coded literal:
  - `Polytopes.lean:207`, `:283`, `:303`, `:325`
  - `RootSystems.lean:109–110` (A_n closed form) and `:211–212` (D_n as `if n = 3 then 2 else 8`)
  - `E6_classII` and `E7_classII` use the literals `3 2` and `4 3` (`:331`, `:371`)
- So "`d ≥ 3` regular polytope classification" and "complete ADE classification" are formal only after the geometry has been assumed.
- The receipt's "formally proved" (`PI_DICHOTOMY_RECEIPT.md:7–9`, `:12–16`) overclaims. The covering radii are assumed or packed into algebraic formulas, not derived in Lean.

**H2. The Leech Class II result is not formally proved.**
- `leech_spherical_cov_pi_defect` (`LeechDecoupling.lean:327–329`) and conjunct 3 of `leech_euclidean_vs_spherical_split` (`:345–347`) are arithmetic lemmas: for any p, q with q < p ≤ 3q/2, p/q is not π-rational. Nothing ties p/q to Λ₂₄(4).
- `spherical_9design_S23_covering_gt_half` (`:290`) is never applied to the Leech shell.
- `leech_type3_witness_exact` (`:308–311`) and `leech_deep_hole_exact` (`:316–318`) are plain numeral identities such as `5*5+23 = 48`.
- Rationality of t², the lower bound 1 < t², and the design property for arbitrary p all live only in prose or Python.
- The receipt's claim of "proving Class II … in 5 lines" (`RECEIPT:20`, `:66`) misstates what is formal.

**H3. Six of the ten R5 must-fail controls throw their own error codes.**
- `r5_1`, `r5_2`, `r5_3`, `r5_4`, `r5_5` and `r5_8` (`verify_pi_dichotomy.py:1229–1288`) each raise the expected code from their own `check_cond`. They never reach a production verifier path.
- `r5_4` tests `nm % 2 == 0`, which is not the production check (`gcd`, `:261–266`).
- Only `r5_6`, `r5_7` and `r5_9` exercise real verifiers. `r5_10` exercises a real parser, but with synthetic input.
- This contradicts the receipt's claim at `RECEIPT:77`.

### Medium

**M1. The S¹ n-gon theorem is a tautology.** `IsRationalPiAngle a b := b ≥ 1 ∧ a ≤ b` (`Polytopes.lean:44`) makes `regular_ngon_classI` (`:48–50`) trivially true. It does not use the Chebyshev predicate at all.

**M2. Python checks most covering radii only one-sidedly.**
- It evaluates a single candidate hole. That gives an upper bound on t_cov, not proof of the global optimum. Locations: `:415`, `:428`, `:464`, `:482–487`, `:520`, `:533–536`, `:550–553`, `:630–633`.
- Optimality rests on assumed facet-transitivity.
- The V₆₀₀ covering is never computed. It is only asserted to equal V₁₂₀'s (`:629–634`).

**M3. The optimality lemmas are not connected to the theorems that need them.**
- `A_n_denom_le_mid` (`RootSystems.lean:46`) is not used by `A_n_cov_pi_rational_iff`.
- `D_n_spinor_is_min` (`:214–216`) proves only `8k ≤ 8n ∧ 8 ≤ 2n`, which does not encode the claimed minimum.
- The `E*_min_tcov_sq_certified` results are not linked to `E*_classII`.

**M4. Python's static Lean scan and axiom-count gate are weak.**
- The regex at `:1172` misses `admit`, `implemented_by`, `extern`, `Classical`, `ofReduceBool` and `trustCompiler`.
- Live mode requires only 120 parsed entries, not 128, and never checks theorem names (`:1200`).

**M5. No `LICENSE`, `ATTRIBUTION.md`, or SPDX headers anywhere.** None of the 11 files has them. This blocks upstreaming.

### Low

- **L1. Fragile proof term.** In `RootSystems.lean:244`, `Or.inl trivial` typechecks only if `simp only`'s Nat-literal simproc has already rewritten `3 = 3` to `True`. A live build needs to confirm this.
- **L2. Summary theorem omits three polytopes.** `all_regular_polytopes_ge3_summary` (`Polytopes.lean:353–373`) leaves the 5-cell, 600-cell and 120-cell out of its "not Class I" conjuncts, although its docstring implies they are covered. `UniversalTheorem.lean:49–51` does include them.
- **L3. Uniqueness claimed but not proved.** The E₈ docstring says the minimum is achieved uniquely at node 1 (`RootSystems.lean:400–402`). The statement proves only ≥. Uniqueness is true numerically.
- **L4. Informal claims and rhetoric in the receipt.**
  - Class IV emptiness and the remark about perturbing A₃ are never formalised (`RECEIPT:21`).
  - "Exactly six … in all of mathematics" and "(A⁻¹)_kk grows linearly" are rhetorical (`RECEIPT:14`).
- **L5. The 11-design check relies on an unstated assumption.** It uses the distance distribution from a single vector (`LeechDecoupling.lean:71–85`, `py:1001–1053`). That is valid only via distance-invariance plus Delsarte's criterion, which is assumed and not stated.
- **L6. Tautological conjunct.** `nonvacuity_pi_dichotomy` includes `E6_cartan_inverse_certified = rfl` (`UniversalTheorem.lean:95`), which is true by proof irrelevance and proves nothing.
- **L7. Axiom coverage is not complete.** `VerifyAxioms.lean:3` says it covers "EVERY exported theorem". About 40 public lemmas are not printed, including the `ZPhi`/`ZPhiSqrt2`/`ZSqrt2` simp lemmas, `ext`, `mul_comm`, `mul_assoc`, `one_mul`, `conj_*` and `ofInt_mul`. Those that are used are covered transitively.
- **L8. Internal tracking ID.** `track-s249` appears at `RECEIPT:1` and `verify_pi_dichotomy.py:4`. There are no `[REDACTED_SECRET:unix_home_path]`, `$HOME`, `STRIKE*` or `LOCK-C*` strings.
- **L9. Novelty tags and citations.**
  - `N0` for Niven, Lehmer, Kronecker, Coxeter and Conway–Sloane is honest.
  - The "`N2` candidate" tag for the Leech decoupling overstates things, since it is a standard Delsarte / Fazekas–Levenshtein linear-programming argument with one witness.
  - The citations lack full bibliographic details.
  - I could not verify the DSV arXiv ID `0906.1427` or the 232-orbit count.

---

## What needs to change before promotion

1. Reword the receipt to say what is actually formalised: Chebyshev and norm obstruction theory applied to supplied algebraic parameters. Present the geometric derivations and the Leech argument as informal or Python-checked.
2. Route all ten R5 controls through production verifier functions.
3. Add `LICENSE`, `ATTRIBUTION.md` and SPDX headers, and remove `track-s249`.
4. Close the Python scan gaps: complete the forbidden-token list and require all 128 named axiom entries.
5. Run the live `lake build` and `VerifyAxioms.lean` and record the output.

**PROMOTE_TO_F0_AND_UPSTREAM: NO**
