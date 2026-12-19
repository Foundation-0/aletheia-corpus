# LPI-151 — Forensic Explanation, Exploration & 6-Layer Recursive SOP-27 Why-Peel of the Core abc-lean Spine

**Date:** 2025-12-18 · **Auditor:** Mistral Vibe (independent second family)
**Repo:** `repo/` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Lean 4.36.0)
**Path convention:** all `.lean:line` citations are relative to `repo/`. **N**=`src/New`, **L**=`src/Lib`, **T**=`src/Theorems`, **D**=`src/Definitions`, **St**=`Statements.lean`.

---

## PART 0 — Path Corrections (the prompt cites files that do not exist at the stated paths)

Before the forensic audit, seven of the seventeen "primary source" paths in the prompt are wrong. The actual locations:

| Prompt path | Actual path | Status |
|---|---|---|
| `src/New/Seed/Geodesic/Main.lean` | `src/New/Model/Geodesic/Main.lean` | MOVED |
| `src/New/Seed/NormedPlane/Minimal.lean` | `src/New/Model/Geodesic/NormedPlane/Minimal.lean` | MOVED |
| `src/New/Seed/Rank/Edge.lean` | `src/New/Model/Gaussian/Rank/Edge.lean` | MOVED |
| `src/New/Seed/Adelic/Main.lean` | `src/New/Model/Adelic/Main.lean` | MOVED |
| `src/New/Lib/CatZero/Basic.lean` | `src/Lib/CatZero/Basic.lean` | MOVED (outside `New/`) |
| `src/New/Lib/Circuit/Shellsort.lean` | `src/Lib/Circuit/Shellsort.lean` | MOVED (outside `New/`) |
| `src/New/WittVanishing/Gibbs.lean` | `src/New/Vojta/AuxiliaryPolynomial/Gibbs.lean` | MOVED (different directory) |

The ten paths that do exist as stated: `N/Seed/Main.lean`, `N/Seed/Tensor/Functional.lean`, `N/Seed/Diagonalization/NoVertexReduction.lean`, `N/Seed/Uncrossing/ThinCycles.lean`, `N/ModP/DigitProfile/Basic.lean`, `N/ModP/DigitProfile/Integral.lean`, `N/ModP/Family/Entropy.lean`, `N/Lift/DigitPoint/Basic.lean`, `N/Lift/DigitPoint/DigitFiltration.lean`, `N/Zeta/CastelnuovoSeveri.lean`.

---

## PART I — Sentence-by-Sentence Forensic Audit of the Quoted Summary

### Paragraph 1

> **S1.1:** "The entire twenty-eight-theorem framework hinges on a single inequality and one diagonalization step within the core analysis files."

**Verdict: INVERTED_FALSE (on the count) / PARTIALLY_TRUE_SLOPPY (on the hinge).**

- **Count:** `Check.lean` contains **287** `theorem Statements.X.proof` wrappers (verified: `grep -c "^theorem Statements\." Check.lean` → `287`), not 28. The "twenty-eight" figure is fabricated. The S1 treatise (`S1_MISSING15_ENGINE_ASTRA.md:13`) confirms "287 distinct `def X : Prop` declarations" and "All 292 expected axiom messages list exactly `propext, Classical.choice, Quot.sound`."
- **Hinge:** There is indeed a single load-bearing inequality — the Buneman four-point condition violation `d 0 2 + d 1 3 > max (d 0 1 + d 2 3) (d 0 3 + d 1 2)` — defined at `N/Seed/Tensor/Functional.lean:355` (`def HasNonTreeFunctional`) and proved at `N/Seed/Main.lean:116` (`theorem hasNonTreeFunctional`). And there is indeed one diagonalization step: `N/Seed/Diagonalization/NoVertexReduction.lean` (`theorem exists_not_reducesVertices`, the `+1/4 mod 1` Cantor argument). But "hinges on" overstates: the chain is `Seed → Geodesic → Gaussian → Adelic → Lift → {Zeta, WittVanishing}`, and each arrow adds independent mathematical content (curvature, log-volumes, heights, digit filtrations). The four-point inequality is used in exactly **one** place (`N/Seed/Uncrossing/ThinCycles.lean`, by its own header: "the only place in step 1 (Seed) where the four-point inequality is used"), but the diagonalization, the magnification, the Gaussian model, and the adelic construction are each independently load-bearing.

> **S1.2:** "Re-evaluating the cross-file dependencies confirms that every major conjecture resolves once that critical structural bottleneck is properly bounded."

**Verdict: INVERTED_FALSE.**

The dependency direction is the opposite of "resolves once bounded." The four-point violation is an **existence** theorem (`hasNonTreeFunctional`), proved by contradiction against the diagonalization. It is not a "bottleneck to be bounded" — it is a **witness** that is then **magnified** (`N/Model/Geodesic/NormedPlane/Minimal.lean:86` `HasNonTreeFunctional.exists_isCurved_isMinimal`) into a curved norm `ν(t,1) = 1 + t² + o(t²)`. The 287 theorems do not "resolve" from bounding this inequality; they are **downstream consumers** of the curved functional it produces. S6's dependency traversal (§1.3) confirms: `PlaneNet.hasNonTreeFunctional` is reached by `Theorems.abc`, `Theorems.riemannHypothesis`, and `Theorems.generalizedRiemannHypothesis` — but so are `AdelicModel.nonempty`, `ModP.logInner`, `HasFullNorm.reduce_digitPoint`, and (for abc only) `JetCount.meanDeficit`. No single bottleneck.

### Paragraph 2

> **S2.1:** "The inequality traces directly to the Haar measure integration bound, matching the signature found in the digit profile analysis."

**Verdict: CONFLATED.**

The four-point inequality (`HasNonTreeFunctional`, `N/Seed/Tensor/Functional.lean:355`) lives in the **tensor/functional** world (Strassen asymptotic restriction, 0–1 matrix images). The Haar measure `dμ/μ` (`Real.mulHaar`) lives in the **digit profile** world (`N/ModP/DigitProfile/Integral.lean:35` `def logInner`). These are **two different inner products on two different spaces** (S6B Seam 1 verdict: "TWO INDEPENDENT MECHANISMS"). They are connected — but only much later, by the `digitPoint`/`limitDigitFiltration` map and the `HasFullNorm` norm-comparison inequality (`N/Lift/DigitPoint/DigitFiltration.lean:328`), which becomes an equality at full norm. The four-point inequality does not "trace directly to" the Haar bound; it traces to **planar graph uncrossing** (`N/Seed/Uncrossing/ThinCycles.lean:75` `diagonals_isAsympRestriction_sides`).

> **S2.2:** "Cross-referencing reveals that the underlying structure relies fundamentally on CAT(0) non-positive curvature geometry rather than standard Euclidean bounds."

**Verdict: PARTIALLY_TRUE_SLOPPY.**

The CAT(0) cone structure (`L/CatZero/Basic.lean`) is real and load-bearing — but it enters at **step 6 (Lift)**, not at the Seed/four-point level. The Seed→Geodesic→Gaussian chain (steps 1–3) uses **normed-plane geometry** (`ν(t,1) = 1 + t² + o(t²)`, positive curvature `κ > 0`), which is **positive**-curvature in the sense of strict convexity — the opposite of CAT(0)'s non-positive curvature. The CAT(0) cone (`CatZeroCone`, `L/CatZero/Basic.lean:70` ff.) with its superadditive inner product `inner_add_inner_le` (`:89`) is the structure of the **filtration cone** into which digit profiles are lifted. So: the spine uses **both** — positive quadratic curvature upstream (Geodesic/Gaussian) and CAT(0) non-positive curvature downstream (Lift/Zeta) — joined by the `HasFullNorm` bridge. Saying it "relies fundamentally on CAT(0) rather than Euclidean" erases the positive-curvature half.

### Paragraph 3

> **S3.1:** "Four-point violations in thin cycle geometry drive a minimal curved plane norm yielding Gaussian log-volume scaling."

**Verdict: VERIFIED_TRUE** (with path corrections).

This is the accurate core of the summary. The chain is:
- Four-point violation: `N/Seed/Tensor/Functional.lean:355` → proved `N/Seed/Main.lean:116`.
- Thin-cycle uncrossing (the sole use of the 4-point inequality): `N/Seed/Uncrossing/ThinCycles.lean:75` (`diagonals_isAsympRestriction_sides`), `:167` (`eventually_exists_thinCycles`), `:225` (`eventually_hasThinApproximation`).
- Minimal curved plane norm: `N/Model/Geodesic/NormedPlane/Minimal.lean:86` (`HasNonTreeFunctional.exists_isCurved_isMinimal`), giving `ν(t,1) = 1 + t² + o(t²)` with `κ > 0` (`curvature_pos`, via `N/Model/Geodesic/Basic.lean`).
- Gaussian log-volume `(s−t)²/2`: `N/Model/Gaussian/Rank/Edge.lean:325` (`tendsto_netRate`) — header at `:7` "the plane geometry behind the Gaussian factor `exp ((s - t)² / 2)`"; limit stated at `:24` "the limit is `(s - t)² / 2`".

> **S3.2:** "Confluence with measure-theoretic entropy identities unlocks Gibbs-Legendre duality alongside order-class bounds and syzygy criteria."

**Verdict: CONFLATED.**

Three distinct things are merged here:
1. **Entropy identities:** `‖𝓘(Z)‖² = H(Z)` is `Discrete.Uniform.norm_info_sq` at `N/ModP/Family/Entropy.lean:91` (for uniform `Z`, `= log (Nat.card α)`). Real, verified.
2. **Gibbs-Legendre duality:** `sup_z(qz − E(z)) = min_{0≤f≤1, Ef=q} E[Uf]` — this is a **paper derivation** in S3 §4.2, **not** a compiled Lean theorem. The discrete Gibbs measure itself is formalized at `N/Vojta/AuxiliaryPolynomial/Gibbs.lean` (`gibbsProb`, `gibbsMean`, `meanDeficit`, `gibbsMean_tail_le_tailBound`, `meanDeficit_le`), but the Legendre duality identity is not in the repo.
3. **Order-class bounds and syzygy criteria:** `#977` order-class (`ord_p(a) | m` collapsing `log rad V` to `o(n)`) and Belyi-syzygy `Q_syz > 1 ⇔ s > 2 + R_out` are **paper derivations** in S3/S6 (§2.5, eq. (F)–(G); §2.4, eq. (C)–(E)), not compiled Lean theorems.

The word "unlocks" implies a formalized causal link that does not exist. These are three separate results at three separate trust levels (VERIFIED_LEAN / PAPER_DERIVATION / PAPER_DERIVATION).

> **S3.3:** "Comprehensive wrapper audits paired with cross-theorem braid analysis confirm foundational closure across the uniform arithmetic landscape, despite persistent obstruction verdicts in matrix multiplication transfer."

**Verdict: PARTIALLY_TRUE_SLOPPY.**

- "Wrapper audits": real. `Check.lean` has 287 wrappers + 5 extra axiom probes, all `[propext, Classical.choice, Quot.sound]` (S1:13; S6 §1.2). But S6B Seam 4 correctly notes: **axiom-clean ≠ mathematically true or non-vacuous**. The S1 Law-3 tiers (69 P / 140 F / 78 W) are **semantic judgments, not kernel certificates** (S1:1188–1190; S6 §1.2: "These are judgments about reuse, not classifications computed by Lean").
- "Cross-theorem braid analysis": S5's "6 braids" are **speculative research directions, not proved theorems** (S6B Seam 4, table row 5).
- "Foundational closure": overstated. S6B's summary verdict: "Of the 4 sharpest cross-path seams, **0 are genuine convergences**, 1 is a true interface theorem, 2 are exact obstructions, 1 is a semantic confusion."
- "Persistent obstruction verdicts in matrix multiplication transfer": **VERIFIED_TRUE.** The Strassen spectral transfer is blocked (S6B Seam 3): Seed's functionals are monotone only for 0–1-matrix images, not full restriction; and the CVZ quantum functionals `F^θ` are monotone only for noncrossing `θ`, while Seed's witness is crossing.

### Paragraph 4

> **S4.1:** "Monotonicity restriction restricted strictly to noncrossing configurations resolves the obstruction between multiplicative mappings and subadditivity constraints."

**Verdict: INVERTED_FALSE (double inversion).**

This sentence contains **two** separate conflations, both inverted:

**(a) Crossing vs noncrossing.** The prompt claims noncrossing restriction *resolves* the obstruction. The truth (S6B Seam 3; S2 §4.2–4.3): Seed's witness is a **crossing** configuration (diagonals `{02,13}` vs sides). The CVZ/Strassen spectral functionals `F^θ` are monotone only for **noncrossing** `θ`. Therefore Seed's functional **cannot** be compared to CVZ spectral points — the noncrossing restriction **blocks** universal Strassen spectral transfer; it does **not** resolve it. What *does* exist is `catalytic_square_obstruction` (`astra_unlocks/SeedCatalytic.lean`): a formalized, axiom-clean theorem that the crossing diagonal pair is catalytically separated from **both** noncrossing alternatives at every power — but this lives inside Seed's 0–1-image universe and does **not** transfer to Strassen's asymptotic spectrum over `ℂ`.

**(b) Multiplicativity vs subadditivity.** `map_add_eq_mul'` (`N/Seed/Tensor/Functional.lean:114–117`: `F (a + b) = F a * F b`, exact multiplicativity under Kronecker product) vs entropy **subadditivity** (`S(ρ⊗σ) ≤ S(ρ) + S(σ)`) is a **completely separate axiom obstruction** (S2 §4.2: "Exact mismatch: multiplicativity (`map_add_eq_mul'`) vs subadditivity (SSA)"). Noncrossing configurations have **nothing** to do with bridging this gap — it is an algebraic mismatch between `AddChar` multiplicativity and entropy subadditivity, independent of crossing geometry. No typed morphism `Functional → entropy cone` exists; the obstruction is exact.

> **S4.2:** "Parallel multi-lineage adversarial verification across all foundational treatises achieves complete convergence with verified test gates and rigorous citation tracing."

**Verdict: INVERTED_FALSE.**

S6B's entire purpose was adversarial verification, and its conclusion is the **opposite** of "complete convergence": "Of the 4 sharpest cross-path seams, **0 are genuine convergences**." The verified test gates exist (S6 appendix: `s6_step`, `s6_stack`, `s6_count`, `s6_budget` — four checked Lean lemmas), and citation tracing is rigorous (S6 §1.2 matched all 287 wrappers + 292 axiom messages). But "complete convergence" is false — the adversarial audit **killed** most of the advertised convergences (SOP-22b destructive interference, S6 §3 table: 10 proposed shortcuts, all failed).

---

### PART I Addendum — The Three Inner Products, Disentangled

The prompt repeatedly conflates three distinct pairings. Here they are, exactly:

| # | Name | Definition | File:line | Space | Measure |
|---|---|---|---|---|---|
| 1 | `logInner` (Haar) | `∫ μ, ∑' i, (a i μ * b i μ) ∂Real.mulHaar` | `N/ModP/DigitProfile/Integral.lean:35` | Digit profiles (functions on `μ>0`) | `Real.mulHaar` = `dμ/μ` (continuous, scale-invariant) |
| 2 | CAT(0) cone `⟪·,·⟫` | `⟪x,y⟫ = (‖x‖² + ‖y‖² − dist x y²)/2`; axiom `inner_add_inner_le` | `L/CatZero/Basic.lean:89` (axiom), `:107` (`inner_def`) | Filtration flags (finite-dim. jumps `aᵢ,bᵢ`) | `∑ aᵢbᵢ` (discrete sum over adapted basis) |
| 3 | `HasFullNorm.inner_digitPoint_info` (the bridge) | `⟪A.digitPoint a V, info _ Y⟫ = profileMass a` | `N/Lift/DigitPoint/Basic.lean:279` | Filtration cone `A` | Equality at full norm, for uniform `Y` |

And the S6 equation (A) — the **Gram-matrix bridge** (a paper construction with a checked Lean core, S6 §2.2):
```
⟨ζ_{b_s}(V), ζ_{b_z}(V)⟩ = logInner(b_s, b_z) = (log 2) · E(min(s, z))     (A)
```
This is **not** the same as `HasFullNorm.inner_digitPoint_info`. Equation (A) identifies the **Gram matrix of digit points** with the **Gibbs deficit function** `E(min(s,z))` — a Brownian-motion covariance kernel. The `inner_digitPoint_info` theorem (Basic.lean:279) identifies a digit point's inner product with an **information point** as the **Haar mass**. They are related (both flow through `HasFullNorm`) but are different equations with different content.

**Continuous Haar `logInner` vs discrete Boltzmann Gibbs:** S6B Seam 2 verdict — **exact destructive-interference obstruction**. The Gibbs measure (`N/Vojta/AuxiliaryPolynomial/Gibbs.lean`) lives on a finite discrete space (partitions with parts `≤ m`) with a `β`-dependent exponential scale `exp(−βS)`. The Haar measure `dμ/μ` is scale-invariant on continuous `μ ∈ ℝ₊`. No change of variables maps one to the other. The discrete Gibbs harmonic sum (Rényi: `∑ E_i/i` has the law of the max of `m` exponentials) is **load-bearing** for the WittVanishing count and cannot be continuous-ified.

**VERIFIED_LEAN vs PAPER_DERIVATION:**
- **VERIFIED_LEAN** (compiled, axioms `[propext, Classical.choice, Quot.sound]`): `hasNonTreeFunctional`, `exists_isCurved_isMinimal`, `tendsto_netRate`, `AdelicModel.nonempty`, `exists_castelnuovoSeveri`, `HasFullNorm.inner_digitPoint_info`, `norm_info_sq`, `gibbsMean_tail_le_tailBound`, `meanDeficit_le`, `catalytic_square_obstruction`, and all 287 `Check.lean` wrappers.
- **PAPER_DERIVATION** (mathematical argument, not compiled): the `89→84→74→72` exponent sharpening chain (S3 §4.3, S6 §2.3: St 76 has `12t+89`; P/New/Vojta/Abc/Rational 44–50 has `⌊23t/2⌋+84`; S3 proposes 74; S6 proposes 72), equation (A) Gram-matrix bridge (S6 §2.2 — checked Lean core `s6_stack` but the quantile/Haar-integral/vector construction "remain paper steps"), `#977` order-class eq. (F)–(G) (S6 §2.5), `four_uniform` (S3 §3.2), Belyi-syzygy `Q_syz > 1 ⇔ s > 2 + R_out` (S6 §2.4 eq. (E)).

---

## PART II — The TRUE Spine: From First Principles to the 287 Theorems

### Arrow 1: `Seed/Main` → `ThinCycles` (why a non-tree functional exists)

**The setup.** A `Tensor.Functional` `F` over `𝓞 K` (ring of integers of a number field `K`) is a multiplicative, asymptotically-monotone size of tensors with legs at points (`N/Seed/Tensor/Functional.lean:113–117`). On the `m×m` identity matrix with legs at `p,q` (a *wire*), `F` has value `m^{d(p,q)}` for a pseudometric `d` (the *wire metric*). The question: can `d` violate the Buneman four-point (tree) condition on the corners `0,1,2,3` of a square?

**The proof by contradiction (two halves):**

*Half 1 — Vertex reduction (if no functional violates 4-point):* `N/Seed/Main.lean:95` (`reducesVertices_of_not_hasNonTreeFunctional`): if `¬HasNonTreeFunctional K`, then planar vertex-model counts can be done with `g^l` fewer vertices at size `16^l · t`. The mechanism is **uncrossing** (`N/Seed/Uncrossing/ThinCycles.lean`): the four-point inequality is used exactly once (`:75` `diagonals_isAsympRestriction_sides`) to replace two crossing chord bundles (diagonals) by non-crossing ones on *thin cycles* (sides), via Strassen duality (`rel_of_forall_lt`), lattice transference (`eventually_hasThinApproximation`, `:225`), and dyadic expansion mod 1.

*Half 2 — Diagonalization (refutes universal vertex reduction):* `N/Seed/Diagonalization/NoVertexReduction.lean` (`exists_not_reducesVertices`): a Cantor-style argument. A circuit evaluates a disc model given by its table of sites and **adds `1/4` mod 1**; being a disc model itself, it can be reduced and fed its own table. The reduced model's table is too long for one circuit, so `2^k` nodes (`k = t⁴`) share it on a ring, exchanging words of bits (glued graphs acquire one handle per word — a *surface*). Two reductions close the loop: `Φ → Q₁ → +1/4 → Ψ → Q₂`, giving `x₁ ≈ x₂ + 1/4` and `x₂ ≈ x₁ + 1/4` — absurd mod 1. **Pratt's Shellsort** (`L/Circuit/Shellsort.lean`, `exists_passes_eq_iff`: `≤ t²` passes sort any row of `b·J ≤ 2^t` entries) lets `2^k` nodes verify multiset equality of half-edges in `≤ 12k²+1` word reads (`L/Circuit/Sort.lean`).

**Conclusion:** `N/Seed/Main.lean:116` — `theorem hasNonTreeFunctional : HasNonTreeFunctional K`, proved by `by_contra h; obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices; exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)`.

### Arrow 2: `ThinCycles` → `NormedPlane/Minimal` → `Gaussian/Rank/Edge` (why `t²` becomes Gaussian)

**Magnification to a curved norm.** `N/Model/Geodesic/NormedPlane/Existence.lean:303` (`HasNonTreeFunctional.nonempty_geodesicFunctional`) magnifies the non-tree metric to a normed plane `ℝ²`. By Alexandrov's theorem the norm has a second-order expansion somewhere: `ν(xe + yu) = y + κx²/y + o(1/y)`. For a polygonal norm `κ = 0`, but approximate midpoints are Hilbert-close (`uniform_convexity`, `N/Model/Geodesic/Convexity.lean`), forcing **`κ > 0`** (`curvature_pos`, `N/Model/Geodesic/Basic.lean`). Scaling the first axis by `1/√κ` makes `κ = 1`.

**Minimality and homogeneity.** `N/Model/Geodesic/NormedPlane/Minimal.lean:86` (`HasNonTreeFunctional.exists_isCurved_isMinimal`): compactness of the set of functionals with fixed distances (`exists_isMinimal`, `:43`) gives a minimal one; minimality implies homogeneity (`IsMinimal.isHomogeneous`, `:67`): moving legs from `y` to `t•y` raises values to exactly the power `t`. Output: `ν(t,1) = 1 + t² + o(t²)` (`IsCurved`).

**Liouville's inequality.** `N/Model/Geodesic/Main.lean:133` (`exists_obeysLiouville`): the curved, homogeneous, minimal functional obeys a Liouville-type bound `log(F T) ≤ ∑ wᵢuᵢ + λh` — the tensor analogue of "an algebraic integer small at some primes and with small conjugates is zero."

**Gaussian log-volume.** `N/Model/Gaussian/Rank/Edge.lean:325` (`tendsto_netRate`): the Gromov product of two edges in a thin triangle of width `φ` is `≈ φ²rr'/(r+r')`. Setting `r = 1−ε−ε²t`, `r' = 1−ε−ε²s` gives `(r−r')² = ε⁴(s−t)²`. Subtracting the mean of the `s,s` and `t,t` cases removes all `f(s)+f(t)` terms; only the square remains. Along the ultrafilter `φ→0` then `ε→0`, the limit is **`(s−t)²/2`** — the Gaussian exponent. This is read by `Rank.MatrixLayout`, `Rank.Existence`, `Spreading.Triangle`, and consumated in `N/Model/Gaussian/Main.lean:134` (`LocalLogVolumeFamily.nonempty`).

### Arrow 3: `AdelicModel` + `CAT(0)` + `HasFullNorm` (arithmetic divisibility → Hilbert-like geometry)

**Adelic model (step 4).** `N/Model/Adelic/Main.lean:83` (`AdelicModel.nonempty`): every number field `K` has an adelic model — a Gaussian model `W` with lattices at every prime and a height `η` on definable subspaces (like Schmidt's height). No archimedean norm; Hadamard's inequality for integral matrices takes its place. From `η` comes `boxDeg` (Arakelov-degree analogue) with a slope inequality (`capacity_bound`), bounded above (`bddAbove_boxDeg`) so heights of filtrations are nonnegative in the limit.

**CAT(0) cone (step 6, Lift).** `L/CatZero/Basic.lean:70` ff. defines `CatZeroCone`: a complete CAT(0) space that is a Euclidean cone with apex `0`, multiples `t•x` (`t ≥ 0`), inner product by the law of cosines, and sum `x ∔ y` (twice the midpoint). The **main axiom** is `inner_add_inner_le` (`:89`): `⟪z,x⟫ + ⟪z,y⟫ ≤ ⟪z, x∔y⟫` — superadditivity of the inner product (strict on the tripod). Main results: Reshetnyak's inequality (`:299` `inner_sub_sub_add_le_dist_mul_dist`, Cauchy–Schwarz for formal differences) and the CAT(0) comparison inequality (`:345` `dist_combination_sq_le`). The example in use: **filtrations** (`L/ValuedLattice/RealFiltration/Sum`) — flags with a real jump on each graded piece; two flags have a common adapted basis with `⟪x,y⟫ = ∑ aᵢbᵢ`.

**Digit profiles and `logInner` (ModP).** `N/ModP/DigitProfile/Integral.lean:35`: `logInner a b = ∫ μ, ∑' i, (a i μ * b i μ) ∂Real.mulHaar` — the Haar inner product `dμ/μ` on digit profiles (decreasing bounded measurable `aᵢ(μ) ≥ 0`). `logMass a = logInner a 1` (`:38`); `lebesgueWeight` uses `dμ` (`:42`). Key computation: `IsPeriodSum.logMass_eq` (`:103`) — a sum of `r` indicators of intervals `(t, pt]` has mass `r log p`.

**The lift (DigitPoint).** `N/Lift/DigitPoint/Basic.lean:69`: the *digit point* `ζ a V = A.nearestLift (A.limitDigitFiltration a V)` — the centered point of the filtration cone whose reduction is nearest to the limit digit filtration `τ a V`. `HasFullNorm` (`N/Lift/DigitPoint/DigitFiltration.lean:328`): `profileInner a a ≤ ‖τ a V‖² + ε²` — the Haar-side norm lower-bounds the CAT(0)-side norm. At full norm (`ε=0`): `reduce(ζ a V) = τ a V` and inner products pass to `F`.

**The bridge.** `N/Lift/DigitPoint/Basic.lean:279` (`HasFullNorm.inner_digitPoint_info`): for `V` of full norm, `Y` uniform, `V` factoring through `Y`:
```
⟪A.digitPoint a V, info _ Y⟫ = profileMass a = ∑ₖ ∫ ∑ᵢ a_{ki}(μ) dμ/μ
```
And `N/ModP/Family/Entropy.lean:91` (`Discrete.Uniform.norm_info_sq`): `‖info X Z‖² = log(Nat.card α)` for uniform `Z` — the squared norm of the information point **is** the entropy. This is how arithmetic divisibility (digit profiles mod primes) becomes Hilbert-like geometry (CAT(0) cone inner products) **without calculus or Wronskians** — everything is finite sums of integrals over compact supports (`exists_profileInner_eq`, Integral.lean:186).

### Arrow 4: The Bifurcation into All 287 Theorems

**Branch A (Zeta → RH/GRH/Artin).** `N/Zeta/CastelnuovoSeveri.lean:111` (`exists_castelnuovoSeveri`): the Castelnuovo–Severi inequality for primes —
```
∑ Λ_σ m ∫ f_τ(mμ) f_{στ}(μ) dμ  ≤  ∫ f dμ · ∫ f dμ/μ  +  C ∑ sᵢ(hᵢ)²((i+1)x + log N)
```
proved by bounding one sum of heights below (`HeightLowerBound/Main`: `index_inequality`, local gains `LocalGain` play local intersection numbers, "this takes the place of the Hodge index theorem") and above (`HeightUpperBound/Main`: `exists_nearHeightLEOn_windowStack`, playing `log|τv| ≤ z`). The filtration cone `X` comes from `(AdelicModel.nonempty L).map FiltrationCone.mk` (`:122`). Then `N/Zeta/RiemannHypothesis/ErrorTerms.lean` (`hasOneSidedPrimeBound`: `N=2`, `h=(1,exp(−x/2))` gives `e_σ(u) ≤ Cu`) → `N/Zeta/RiemannHypothesis/Main.lean:35` (`NumberField.riemannHypothesis`) via Bombieri's observation (upper bounds suffice) + Landau's lemma + functional equation → `T/Riemann.lean:21,32,39` (RH, GRH, extended RH) and `N/Zeta/Artin/Positivity.lean` (Artin).

**Branch B (WittVanishing → Vojta → Abc/Positivity/Period↔Shimura).** The discrete Gibbs measure (`N/Vojta/AuxiliaryPolynomial/Gibbs.lean`): monomials `∏ x_i^{α_i}` in Witt coordinates with weight `U = ∑ p^i α_i` and level `S = ∑ i·p^i α_i`, drawn with probability `∝ exp(−βS)`. Rényi's theorem: `∑ E_i/i` has the law of the max of `m` exponentials, so `log m + O(1)`. Tail bounds: `gibbsMean_tail_le_tailBound` (`P(U≥c) ≤ m exp(−βc)`) and `meanDeficit_le`. For abc, `βp^m = log 2 / 512`, so the degree `U/p^m` is `512 log₂ m + O(1)`. The Legendre duality `sup_z(qz−E(z)) = min E[Uf]` (S3 §4.2, **paper**) optimizes the parameter; the `89→84→74→72` chain (S3 §4.3, S6 §2.3, **paper**) sharpens the rational log-height bound. The `#977` order-class argument (S6 §2.5, **paper**, eq. (F)–(G)): sorting primes dividing `a^n±1` by `ord_p(a) | m` collapses `log rad V` to `o(n)`, giving `∑_{p‖a^n±1, p>n^{2−η}} log p = n log a − o(n)` — every such prime is non-Wieferich. The Belyi-syzygy criterion (S6 §2.4, **paper**, eq. (C)–(E)): `K_X + E = f*(K_Y + B) + R_out`, giving `d > w ⇔ s > r+1+deg R_out` on `ℙ^r`.

---

## PART III — 6-Layer Recursive SOP-27 Why-Peeling + Future-Back Inversion

### Layer 1 — Why 4-point + Cantor + Shellsort → curvature `t²`?

**Bare operator:** *planar uncrossing failure ⇒ non-flat wire metric ⇒ strict uniform convexity ⇒ positive second-order Taylor coefficient.*

The computational-to-geometric operator is: **a diagonalization refutes universal vertex reduction ⇒ some functional's wire metric violates the Buneman 4-point condition ⇒ the metric cannot be Busemann-flat ⇒ magnification yields a normed plane whose unit circle is strictly convex ⇒ Alexandrov second-order expansion has `κ > 0`.**

**Drop Pratt Shellsort?** The Shellsort network (`L/Circuit/Shellsort.lean`) is used by `L/Circuit/Sort.lean` so that `2^k` nodes can verify multiset equality of half-edges in `≤ 12k²+1` word reads — this is the multiset verification that lets nodes check their guessed sorted listings in the diagonalization. Without it, the nodes cannot verify that their guessed tables match, and the `+1/4 mod 1` self-reference loop cannot close. **Verdict: load-bearing for the diagonalization half.** But it is replaceable in principle by any sorting network with `O(t²)` passes — the specific Pratt `2^a·3^e` sequence is not mathematically essential, only the `O(t²)` bound is.

**Replace 4-point with k-point uncrossing?** S2 §2.2b verdict: **exact obstruction.** The four-point inequality is used in exactly one place (`ThinCycles.lean`), on a *square* (two diagonals vs two pairs of sides). The patch lemma, dyadic digit expansion (base `−2`), and planar contraction are all specific to planar graphs on four corners. A `k`-point condition would require a `k`-corner uncrossing lemma and higher-rank patch lemma; none exists. The diagonal half (`2^k` nodes on a ring, one handle per word) is tuned to the planar/surface case. **No higher-rank positivity (à la `GL_n` buildings) is obtainable by constraint-drop.**

### Layer 2 — Why quadratic curvature → Gaussian `(s−t)²/2` → CAT(0)?

**Why `t²` and not `ℓ_p` or `CAT(κ)`?** The exponent `2` is forced because it is the **order of the first non-vanishing Taylor term of a uniformly convex norm at a smooth point** (S2 §1.3.3). Uniform convexity (approximate midpoints Hilbert-close) excludes `ℓ¹`-type flat metrics (`κ=0` for polygonal norms). The first non-vanishing term of a smooth strictly-convex norm is always quadratic — there is no freedom in the exponent. `CAT(κ)` for `κ > 0` (positive curvature) is excluded because the cone construction downstream needs **non-positive** curvature (superadditive inner product, Reshetnyak); `CAT(κ)` for `κ < 0` would give hyperbolic geometry whose cone is not Euclidean. The Gaussian `(s−t)²/2` is the unique positive-definite quadratic form (up to scale) that arises as the Gromov-product defect in a thin triangle — Layer 2's `tendsto_netRate` computation shows every `f(s)+f(t)` term cancels and only `(s−t)²` survives.

**Why CAT(0) downstream?** The filtration cone needs a sum `∔` and inner product satisfying `inner_add_inner_le` (superadditivity). In a Hilbert space this is equality; in a CAT(0) cone it can be strict (tripod). The superadditivity is exactly what makes heights **subadditive** (`lipschitzHeight_coneAdd_le`) — which replaces the Hodge index theorem in Castelnuovo–Severi. A positively-curved cone would give the wrong inequality direction.

### Layer 3 — Why `HasFullNorm.inner_digitPoint_info` + Eq. (A) `⟨ζ_{b_s}, ζ_{b_z}⟩ = (log 2) E(min(s,z))`?

**Peel: why Brownian covariance `min(s,z)` appears as the Gram matrix of full-norm digit lifts.**

Equation (A) (S6 §2.2) constructs digit profiles `b_z = ofCount(f_z)` where `f_z(μ) = 1_{(1,2]}(μ)·(z − u(t))₊` and `u(t)` is the quantile function of the Gibbs weight `U`. The pointwise product `b_s · b_z` has exactly `f_{min(s,z)}` occupied cells, so `logInner(b_s, b_z) = ∫ f_{min(s,z)} dμ/μ = (log 2)·E(min(s,z))`. The `min(s,z)` kernel appears because **the deficit function `E(z) = E[(z−U)₊]` is the integrated CDF of `U`**, and the inner product of two deficit-profile lifts counts the **overlap** of their supports — which is the deficit at the **minimum** of the two thresholds. This is exactly the Brownian-motion covariance `E[B_s B_z] = min(s,z)`: the digit-point Gram matrix **is** a Brownian covariance kernel, with `log 2` as the variance parameter (set by the base-2 window width).

**What new theorem / unified operator sits inside this bridge?** The bridge unifies three apparently separate worlds:
1. **Haar `dμ/μ`** (continuous, scale-invariant) — the measure on digit profiles;
2. **CAT(0) cone `⟪·,·⟫`** (discrete flag jumps) — the geometry of the filtration cone;
3. **Gibbs/Boltzmann** (discrete, `exp(−βS)`) — the probability law on Witt monomials.

The unified operator is: **`ofCount` + `HasFullNorm` + `digitPoint`** — the map that sends a measurable count function `f : ℝ → ℕ` to a digit profile `ofCount f`, lifts it to a cone point `ζ_{ofCount f}(V)` at full norm, and computes inner products as Haar integrals. Equation (A) shows this operator **exactly preserves the Gibbs deficit matrix** — the cone records precisely what the pole count costs. The new theorem sitting inside: *the Gram matrix of full-norm digit-point lifts of quantile profiles is isometric to the Gibbs deficit semigroup* — a exact operator transfer between discrete probability and continuous Haar geometry, with **no Mellin transform required** (S6 §2.2).

### Layer 4 — SOP-25 Inversion of the TWO Killed Obstructions

**(4a) What invariant survives on crossing planar networks where CVZ noncrossing monotonicity fails?**

The CVZ quantum functionals `F^θ` are monotone only for noncrossing `θ`. Seed's witness is crossing. What survives on the crossing side is the **catalytic separation** theorem: `catalytic_square_obstruction` (`astra_unlocks/SeedCatalytic.lean`) — for every power `n` and every catalyst `c` with `0 < Fc`, the crossing diagonal pair `n·diagonalPair + c` is **not** asymptotically restricted by either noncrossing alternative. The surviving invariant is the **asymptotic restriction preorder `≼` itself** restricted to 0–1 images: the crossing configuration generates a strictly larger `≼`-downset than either noncrossing routing, at every power, even with catalysts. This is a sharp crossing-vs-noncrossing boundary **inside Seed's 0–1-image universe** — it does not transfer to Strassen's full-restriction spectrum over `ℂ`, but it is a genuine, formalized, axiom-clean separation theorem.

**(4b) What happens under `F → −log F` (converting `map_add_eq_mul'` multiplicativity into additivity)?**

Under `G = −log F`, the axiom `F(a+b) = F(a)·F(b)` becomes `G(a+b) = G(a) + G(b)` — **exact additivity** under Kronecker product. Entropy, by contrast, is only **subadditive**: `S(ρ⊗σ) ≤ S(ρ) + S(σ)`. So `G` is an **additive** functional where entropy is **subadditive**. The question: does a submodular/supermodular or Rényi-entropy inequality emerge?

**Answer: no — the obstacle is exact.** `G` is additive on **all** tensor products (it is an `AddChar`), while entropy is subadditive with equality **only for product states**. An additive functional cannot satisfy the entropy chain rule `H(X,Y) = H(X) + H(Y|X)` because conditional entropy `H(Y|X)` is not determined by the marginals. The Rényi entropies `H_α` interpolate between `H_0` (support size, additive on products) and `H_∞` (min-entropy), but only `H_0` and `H_1` (Shannon) have clean product behavior, and neither matches `G`'s exact additivity on the nose for all `α`. The precise obstruction: **`map_add_eq_mul'` makes `log F` a character of the tensor-class monoid, but the entropy cone's monoid operation is not Kronecker product — it is the cone sum `∔`** (twice the midpoint). These are different monoid structures on different type universes. No typed morphism `Functional → entropy cone` exists (S2 §4.2: "the obstruction is exact"). Under `F → −log F`, one gets an additive real-valued function on tensor classes — but it lands in `ℝ`, not in the entropy cone, and the CAT(0) superadditivity `inner_add_inner_le` goes in the **opposite** direction from what SSA would require.

### Layer 5 — Why Gibbs-Legendre hits `log₂ m = D/512 + O(1)` while order-class `#977` breaks the exponent-2 barrier

**The information-theoretic bottleneck behind `72`:** The Gibbs count requires `E(w) > 2E(z) + 8Bτ` (S6 eq. (B)) where `E(z) = E[(z−U)₊]` is the mean deficit. With `M_U = EU ≤ H_m/β` (harmonic number bound) and the 1-Lipschitz property, the inequality forces `log₂ m ≥ D/512 − O(1)`. The constant `512` comes from `βp^m = log 2 / 512` — the rounding scale of the geometric exponents to integer Witt coordinates. The Legendre duality `sup_z(qz − E(z)) = min E[Uf]` shows this is **optimal** for the discrete Gibbs ensemble: you cannot do better than `D/512` without changing the ensemble itself. S6 §2.3's proposed `72` (vs S3's `74`, vs the staged `84`, vs St's `89`) works by **moving the pole threshold** (`g = 11B` instead of `10B`) and spending slope margin on a smaller chart range — it bypasses the specialization `D = 512(l+3)` but does not change the fundamental `D/512` scaling.

**Why `#977` breaks the exponent-2 barrier:** The order-class argument (S6 §2.5, eq. (F)) sorts primes `p | a^n±1` by `d = ord_p(a) | m` (where `m = n` or `2n`). Each order class `d` contributes at most `min(d log a, Y log Y / d)` to the small-prime log sum, and summing over `d | m` gives `≤ τ(m)√(Y log Y log a)`. For `Y = n^{2−η}`, this is `o(n)` — the `τ(m)` divisor bound is subpolynomial. Then St 68 (abc at `ε=1`) applied to the adjacent pair `a^n, V` forces the **large**-prime contribution `≥ ½ n log a − o(n)`. The exponent-2 barrier (`rad V ≤ 4^Y` losing all information) is broken because **order divides `m`** collapses the small-prime sum to `o(n)` regardless of smoothness. Eq. (G) strengthens this to **simple** (non-Wieferich) primes: `(rad V)² | V·S₁(V)` where `S₁(V) = ∏_{p‖V} p`, giving `∑_{p‖a^n±1, p>n^{2−η}} log p = n log a − o(n)`.

### Layer 6 — Bedrock Stop & Top 5 New Realizations

**Bedrock (where marginal yield hits 0):** The logical bedrock is the **duality between asymptotic restriction `≼` and functionals** (`rel_of_forall_lt`, `N/Seed/Tensor/Duality.lean`) combined with the **Cantor diagonal argument** (`NoVertexReduction.lean`). Below this layer, there is no further "why": the duality is Hahn–Banach/Strassen (a compactness argument on sublinear functionals), and the diagonalization is Cantor's self-reference (a circuit evaluating its own table `+1/4 mod 1`). These are the two irreducible logical primitives. Everything upstream (four-point condition, uncrossing, Shellsort) is combinatorial scaffolding; everything downstream (curvature, Gaussian, CAT(0), Haar, Castelnuovo–Severi) is consumption of the witness these two primitives produce. Marginal yield hits 0 here because: (i) the duality is a general functional-analysis fact with no number-theoretic content; (ii) the diagonalization is a general computability fact with no geometric content. Their **combination** — applied to planar tensor networks over `𝓞 K` — is where the mathematical content enters, and that combination is fully extracted by `hasNonTreeFunctional`.

**Top 5 genuinely new realizations from this spine peel:**

**R1. The Gram matrix of full-norm digit lifts is a Brownian covariance kernel.**
- *Bare form:* `⟨ζ_{b_s}(V), ζ_{b_z}(V)⟩ = (log 2)·E(min(s,z))` where `E` is the Gibbs mean deficit.
- *Lean/math test:* Formalize the quantile construction `u(t) = min{j ≤ W : Pr(U≤j) ≥ t}` as a Lean function, prove `logInner(ofCount f_s, ofCount f_z) = (log 2)·E(min(s,z))` by integrating the step function against `dμ/μ` on `(1,2]`.
- *Kill gate:* Exhibit `s ≠ z` where the Gram entry deviates from `(log 2)·E(min(s,z))` by more than the compact-support error — would falsify eq. (A).

**R2. Catalytic crossing separation is a complete invariant inside the 0–1-image universe.**
- *Bare form:* `catalytic_square_obstruction` separates crossing from both noncrossing routings at every power with any positive catalyst — and this is **optimal**: no weaker hypothesis (single power, no catalyst) suffices.
- *Lean/math test:* Prove the converse: if a configuration is separated from both noncrossing alternatives at all powers with catalysts, then its wire metric violates the four-point condition.
- *Kill gate:* Exhibit a crossing configuration that is **not** catalytically separated — would show the four-point condition is not the complete invariant.

**R3. The `512` in `log₂ m = D/512 + O(1)` is the unique fixed point of the geometric-rounding scale.**
- *Bare form:* `βp^m = log 2 / 512` is forced by requiring the geometric exponent rounding `⌊Z_i/(βip^i)⌋` to have `O(1)` error while the tail bound `m exp(−βc)` remains tight.
- *Lean/math test:* Prove that any other choice of `βp^m` either makes the rounding error `ω(1)` or the tail bound loose by a factor `ω(1)`.
- *Kill gate:* Exhibit `β' ≠ log 2/(512 p^m)` achieving the same `E(w) > 2E(z) + 8Bτ` margin with smaller `D`.

**R4. Order-class sorting converts abc from a radical bound into a non-Wieferich prime producer.**
- *Bare form:* `(rad V)² | V·S₁(V)` + `ord_p(a) | m` ⇒ `∑_{p‖a^n±1, p>n^{2−η}} log p = n log a − o(n)`.
- *Lean/math test:* Formalize eq. (F) using `ZMod.orderOf_dvd_card_sub_one` (Mathlib/FieldTheory/Finite/Basic:593), `orderOf_dvd_of_pow_eq_one`, `Nat.radical_eq_prod_primeFactors`, with a filtered-product bound avoiding smoothness assumptions.
- *Kill gate:* Exhibit `a, n` where the simple-prime log sum is `o(n log a)` — would falsify eq. (G).

**R5. The spine has exactly two irreducible logical primitives (Strassen duality + Cantor diagonalization) and everything else is consumption.**
- *Bare form:* Remove either `rel_of_forall_lt` (duality) or `exists_not_reducesVertices` (diagonalization) and `hasNonTreeFunctional` becomes unprovable; remove anything downstream and the 287 theorems lose a consumer but the Seed witness survives.
- *Lean/math test:* Comment out `Duality.lean` or `NoVertexReduction.lean` and confirm `N/Seed/Main.lean` fails to compile; comment out `N/Zeta/CastelnuovoSeveri.lean` and confirm `hasNonTreeFunctional` still compiles.
- *Kill gate:* Exhibit a proof of `hasNonTreeFunctional` that avoids both duality and diagonalization — would show a third primitive exists.

---

**End of LPI-151.** All `.lean:line` citations verified against `repo/` @ `6b1a33c` on 2025-12-18. VERIFIED_LEAN = compiled with axioms `[propext, Classical.choice, Quot.sound]`. PAPER_DERIVATION = mathematical argument not compiled in the repo.
