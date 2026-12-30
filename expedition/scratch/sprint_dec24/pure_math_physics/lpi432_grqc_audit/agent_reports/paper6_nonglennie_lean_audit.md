# Paper VI (Octonionic Reality): audit of the four Lean files outside Glennie

Repo `lukehutch/gr-qc` @ c49d9242af04 (no license, so all rights reserved). Read-only; nothing compiled (Lean not installed). Declarations are named and paraphrased in my own words; no source text copied. Per-declaration data: `paper6_nonglennie_lean_audit.json`.

Classes: **G** = real math proved; **A** = true arithmetic or algebra, where the physics reading comes only from the name or docstring; **C** = the substantive claim is assumed as a hypothesis or structure field; **T** = tautological, definitional, or by rfl/choice.

## Counts

| File | decls | G | A | C | T |
|---|---|---|---|---|---|
| AlgebrasAndTime | 63 | 23 (15 infra) | 3 | 1 | 36 (rfl `@[simp]` projections) |
| ThermodynamicsAndFoundations | 22 | 12 (6 helper lemmas) | 7 | 2 | 1 |
| ThreeBodyAndAperture | 9 | 2 | 3 | 3 | 1 |
| IntelligenceAndMind | 7 | 3 | 2 | 1 | 1 |
| **Total** | **101** | **40** | **15** | **7** | **39** |

For the 42 `theorem` declarations alone: G 19, A 13, C 7, T 3. Where a theorem bundles several kinds of clause, the class follows the clause carrying the name's claim.

## Strongest genuinely proved results (credit where due)

- **Freudenthal adjoint.** `j3o_freudenthal_adjoint_and_e6_boost` (A:596): X∘X# = det(X)·I on all of J3(O), via an imported cubic identity; a diagonal rescaling preserves det.
- **g2 derivation.** `twoform_3d_lie_vs_7d_g2_derivation` (A:471): explicit derivation of ×7 in the 2-form kernel.
- **Cayley triple rigidity.** `cayley_triple_locks_canonical_7frame_and_counts` (A:399): a linear map that preserves ×7 and fixes 1, e1, e2, e4 is the identity.
- **C⊗H ≅ M2(C).** `quat_lti_fourier_vs_oct_obstruction` (A:818): explicit map, unital, multiplicative, two-sided inverse; complexified octonions have zero divisors.
- **Beta(2,3/2) CDF calculus.** `s6_beta_haar_cdf_exact` (A:678) proves the derivative, strict monotonicity and FTC normalization.
- **Bell associator norm.** `oct_bell_gram_associator_tsirelson_and_hall` (T:369): |[a,Λ,Λb]|² = 4|λ⊥|²|a×b|².
- **Hall bound.** `hall_chsh_general_upper_bound` (T:277): CHSH ≤ 2+6D, any finite space.
- **Gibbs inequality and KL ≥ 0.** Inside `reeb_wolf_discrete_gibbs_kl_exact` (T:88).
- **Kraft bounds.** Prefix-freeness, finite sum < 1/2, tsum ≤ 1/2, tail ≤ (1/2)^(d+1) (T:577–742).
- **Functional equation.** In `plancherel_dft_uniqueness_and_cubic_counterexample` (T:1491): a nonnegative F with the simplex property is additive and equals the identity on [0,1].
- **Kepler bracket algebra.** `kepler_lrl_so4_and_three_body_break` (TB:198): LRL conservation, det T = −2(p·r)|L|², and Cramer invertibility. Caveat below.
- **IVT + compactness.** Least first-passage time (TB:1058).
- **Pigeonhole and eventual periodicity.** IM lines 53, 79, 117.

## Worst overclaims and gaps

1. **`intelligence_uncomputable_and_7d_origin` (IM:298) is propositional logic.**
   - Consciousness, intelligence and "quantum outcome" are bare `Prop`s.
   - "Uncomputable" just means that X is not a function of S. The definition of free will includes that negation, and hypothesis C1 says conscious ⇒ free will. So "deterministic ⇒ not conscious" falls out of unfolding definitions.
   - The "7D origin" comes from a hypothesis that arena D3 implies determinism, plus a case split on a two-constructor inductive.
   - The Lean E1 hypothesis is stronger than the docstring's E1.
   - `ShiftedBy` is an arbitrary predicate, never linked to `condProb`. Setting it to always-False satisfies the structure.
   - `IsClosedSector` quantifies over all types, including Ω itself with Y = id. So it forces S to be injective, which already makes X deterministic. Clause (ii) is therefore degenerate.
2. **`godel_tarski_chaitin_completeness_and_censorship` (T:947) contains no Gödel or Tarski content.** There is no theory or provability predicate. The Futamura clauses are direct instances of assumed s-m-n equations. "Chaitin incompressibility" is a counting inequality with no programs in it. The four-way classifier is a lookup table. Only the Kraft parts are substantive.
3. **"No 3+1D hypercomputation" (T:1251, 1309, 1367, 1439).** Real inequalities plus first-order logic. The Margolus–Levitin step count is defined as a floor formula, not derived. "Computable schedule" and "undecidable Σ⁰₁" are never formalized: D and V are arbitrary functions, and the non-collapse premise that carries the undecidability is assumed.
4. **`aut_cross3_and_bryant_7form_force_so` (A:365).** The docstring says cross-product invariance forces det = 1 and orthogonality. The Lean assumes the derived relation MᵀM = det·I (or the 7D analogue) and proves only the scalar arithmetic.
5. **`cayley_triple_locks...` (A:399) and `twoform...` (A:471).** The group orders (645120, 1344; ratios 480 and 240) and the "kernel dimensions 0 vs 14" are only integer arithmetic checked by `decide`. No groups or dimensions are computed.
6. **`s6_beta_haar_cdf_exact` (A:678).** No sphere, Haar measure or pushforward appears. The CDF is simply defined.
7. **`wigner_associator_and_pbr_disjoint_fibers` (T:540).** The PBR clauses are tautologies: a function is single-valued, and disjoint supports give a pointwise minimum of zero.
8. **`kepler_lrl_so4...` (TB:198).** The Poisson brackets are hand-written definitions with partial derivatives typed in manually, not computed from a bracket operator. Only the (x,y) component of each so(4) relation is checked. The "capture impossibility" clause is a constant function keeping its sign. Nothing about three-body hardness or chaos is formalized.
9. **`open_7d_correlate_preserves_born_marginal` (IM:220).** The docstring claims Y is not a function of S, but S is absent from the statement. "Born" is the number 1/2.
10. **Portal and aperture theorems (TB:440, 931, 998).** Holographic bound, Margolus–Levitin rate, Carruthers–Nieto and exponential stretch are all hypotheses. The S¹ "hit probability" is posited, never derived.
11. **Mislabelled names in the IntelligenceAndMind header.** It cites two theorem names that do not exist in the file (`..._has_cycle_or_primitive` and `closed_sector_dilemma_and_open_born_preserving_witness`).

## Assumption bundles (structures, classes and inductives)

- **`SelectionModel` (IM:258).** The only structure with a Prop-valued field.
  - Data fields: S, X, and a predicate `ShiftedBy` that can be anything.
  - Prop field `func_of_S_no_shift`: conditioning on a function of S never shifts. This is assumed. It is not derived from `closed_sector_conditioning_collapse`, which is about `condProb` and is never connected to the structure.
- **Data-only (no Prop fields):** `Sedenion` (A:219), `Vec3` (TB:69), `PhysicalArena` (IM:251), `FourWayStatus` (T:793).
- **Hypothesis bundles inside theorems:**
  - Consciousness axioms C1/C2, E1 and the arena rule (IM:298).
  - Unitary invariance and I ≥ 0 (T:88, 170).
  - s-m-n equations (T:947).
  - Holographic, ML and CN inequalities (TB:440).
  - Heisenberg, Compton and no-black-hole inequalities (TB:1164, T:215).
- There are no `class` declarations.

## `decide` uses

- A:420: factorial and power products and quotients (48, 645120, 322560, 1344, 480, 240, 384).
- A:491: binomial arithmetic, C(3,2)−3 = 0 and C(7,2)−7 = 14.
- The word "decide" in T:950–1069 is a variable name, not the tactic.

## Verdict on the uncomputability, Born, MLR, hypercomputation, CTD and Stone formalizations

- **Uncomputability of intelligence.** No real computability theory is involved: there is no Mathlib `Computable`, `Nat.Partrec`, `Primrec` or Turing-machine type in any of the four files. "Computable" means X factors through S. "Uncomputable" (that is, not conscious) is excluded by definition plus hypothesis C1. It is a renamed propositional tautology over abstract `Prop`s, packaged with one assumed structure field.
- **Born rule.** There are only two touchpoints:
  - a 4-cell rational table with marginal 1/2 (IM:220);
  - exponent arithmetic λ^x = 1 ⇔ x = 0, plus a genuine but assumption-driven functional equation forcing F = id (T:1491).

  No Hilbert space, Fourier transform or Gleason-type argument.
- **Martin-Löf randomness.** Absent here, though the paper's abstract claims it.
- **Hypercomputation.** Real-arithmetic inequalities and logic. "Computable schedule" is not formalized.
- **CTD and Stone's theorem.** Absent; CTD appears only in a docstring.

Overall: the genuine content (octonion and Jordan algebra, elementary analysis, Kraft and probability inequalities) is credible and sometimes nontrivial. The foundational claims (uncomputability, Gödel/Tarski, no hypercomputation, PBR, Born, 7D origin) live in names, docstrings and hypotheses, not in the Lean statements.
