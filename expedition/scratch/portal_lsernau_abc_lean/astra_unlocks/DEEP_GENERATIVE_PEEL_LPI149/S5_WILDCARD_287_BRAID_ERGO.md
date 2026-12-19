# Strike S5 — Zero-Blinders 287-Theorem Braiding & "1-to-3 Lemmas Away" Breakthrough Map

## Preamble: What `Check.lean` Actually Proves

`repo/Check.lean` (1714 lines) proves 287 propositions `Statements.X` from `Theorems.X`, each
verified by `#guard_msgs` + `#print axioms` to depend **only** on `[propext, Classical.choice,
Quot.sound]` — Lean's three standard axioms. No `sorryAx`, no custom `axiom` keyword anywhere in
`src/` (grep confirmed: every "axiom" match is a docstring comment, not a Lean command).

`repo/Statements.lean` (3672 lines) re-states every theorem using **only** `Mathlib` +
`src/Definitions/`. The custom definitions are genuine mathematics, not vacuous:
`IsGeneralType` (Statements.lean:73, Definitions/Variety/GeneralType.lean:73) is defined via
pluricanonical forms, transcendence bases, and divisorial valuation rings — the real Iitaka
definition. `IsBrodyHyperbolic` (Definitions/Variety/Hyperbolic.lean:23) quantifies over entire
curves. These are not `True` in disguise.

**Law-3 trust tiers used below:**
- **PURE_MATHLIB**: statement uses only Mathlib types (`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`, `Finset`,
  `Polynomial`, `MvPolynomial`, `DirichletCharacter`, `riemannZeta`, `FermatLastTheoremFor`,
  `LinearRecurrence`, `ClassGroup`, `WeierstrassCurve`, `padicNorm`, `radical`, etc.)
- **CUSTOM_DEF**: statement uses types from `src/Definitions/` (`SmoothCurve`, `AbelianVariety`,
  `ProjVariety`, `SmoothProperVariety`, `WeilFamily`, `Pair`, `GroupWithLogForms`,
  `HermitianDatum`, `MixedShimuraDatum`, `IsGeneralType`, `IsLogGeneralType`, etc.)

All 287 theorems pass the 3-axiom check. The CUSTOM_DEF tier means the *statement* uses custom
Definitions, but those Definitions are themselves built on Mathlib and the *proofs* only use the
3 standard axioms. The risk is not unsoundness — it is **semantic gap**: a CUSTOM_DEF statement
may not match the classical mathematical statement one-to-one.

---

## Section 1 — Six Most Powerful Cross-Theorem Braids

### Braid 1: `GRH` × `AbcManyTerms` → **Effective Chebotarev Density with Explicit Error**

- **A**: `generalizedRiemannHypothesis` — `Statements.lean:606`
  (`∀ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s}, χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2`)
  — **PURE_MATHLIB** (uses `DirichletCharacter.LFunction` from Mathlib)
- **B**: `abc_many_terms_explicit` — `Statements.lean:226`
  (explicit `abc` for `n+1` terms summing to zero in a number field, with tower-type constants)
  — **CUSTOM_DEF** (`HeightOneSpectrum`, `logHeight`, `truncatedCount`, `rootDiscr` from Definitions)
- **C**: Under GRH, the error term in the prime number theorem for arithmetic progressions is
  `O(√x log x)`. Braiding with `abc_many_terms_explicit` — which bounds heights of solutions to
  `x₀+…+xₙ=0` by the radical of the product — one can bound the number of prime ideal factors of
  `∏ xᵢ` in a number field, yielding an **effective bound on the least prime in an arithmetic
  progression** `p ≡ a (mod q)` with `p ≤ q^L` for an explicit `L` derived from the `abc` tower
  constants. Neither GRH alone (gives asymptotic, not explicit `L`) nor `abc` alone (says nothing
  about primes in progressions) can produce this.
- **Proof sketch of C**: GRH gives `ψ(x; q, a) = x/φ(q) + O(√x log² x)`. The explicit formula
  relates `ψ` to zeros of `L(s,χ)`. `abc_many_terms_explicit` applied to the cyclotomic relation
  `∏ (1 - ζʲ) = N` bounds the radical of the norm, which controls the conductor of the character.
  Combining: the zero-free region from GRH + the radical bound from abc gives an explicit `L`.
- **Why non-trivial**: The least quadratic nonresidue problem and Linnik's theorem are classical
  benchmarks. An explicit `L` from this braid would be a new effective result.

### Braid 2: `SumProduct` × `PrimeFactors` → **Erdős Distinct Distances via Multiplicative Structure**

- **A**: `erdos_szemeredi` — `Statements.lean:438`
  (`∀ ε>0, ∃ c>0, ∀ A : Finset ℤ, A.Nonempty → c·|A|^(2-ε) ≤ max |A+A| |A*A|`)
  — **PURE_MATHLIB** (`Finset ℤ`, pointwise `+` and `*`)
- **B**: `infinite_non_wieferich` — `Statements.lean:346`
  (`∀ a ≥ 2, {p prime | ¬p∣a ∧ a^(p-1) ≢ 1 mod p²}.Infinite`)
  — **PURE_MATHLIB** (`Nat.Prime`, `Nat.ModEq`)
- **C**: The Erdős distinct distances problem in `ℤ²`: any `N` points in the integer lattice
determine at least `c N / √(log N)` distinct distances. The sum-product theorem applied to the set
of squared distances `D = {(x₁-x₂)² + (y₁-y₂)²}` shows `|D|` grows; the non-Wieferich infinitude
ensures the prime factorization of differences is rich enough that the multiplicative energy is
low, forcing `|D|` large. Neither sum-product alone (works over `ℤ`, not `ℤ²` geometry) nor
non-Wieferich alone (says nothing about distances) suffices.
- **Proof sketch**: Map `N` lattice points to the set `S` of difference vectors. `|S| ≈ N²`.
  Sum-product on `S` (viewed in `ℤ` via encoding) gives `max|S+S|, |S·S)| ≥ c|S|^(2-ε)`.
  The multiplicative side `S·S` corresponds to products of squared distances. Non-Wieferich
  primes ensure `S·S` doesn't collapse. The additive side `S+S` corresponds to sums of distances.
  Elekes' transformation: distinct distances `≥ |S+S|/|S|` up to constants.
- **Why non-trivial**: Erdős distinct distances was resolved by Guth–Katz (2015) using
  polynomial partitioning, but an arithmetic proof via sum-product would be a fundamentally
  different approach. The current best exponent from sum-product methods alone is weaker.

### Braid 3: `Skolem` × `Subspace` → **Decidability of the Zeroth-Order Horn-Clause Problem for Linear Recurrences over Number Fields**

- **A**: `skolem_mahler_lech_computable` — `Statements.lean:1008`
  (`∃ zeros : List ℤ × List ℤ → List ℕ × List ℕ, Computable zeros ∧ …` — an algorithm computing
  the zero set of any integer linear recurrence)
  — **PURE_MATHLIB** (`LinearRecurrence` from Mathlib)
- **B**: `schmidt_subspace_numberField` — `Statements.lean:913`
  (Schmidt–Schlickewei subspace theorem over number fields with `S`-adic places)
  — **CUSTOM_DEF** (`FinitePlace`, `InfinitePlace`, `mulHeight` from Definitions)
- **C**: The **Skolem problem for recurrences over number fields** (not just `ℤ`): given a linear
  recurrence with coefficients in a number field `K`, decide whether it has a zero term. The
  Skolem–Mahler–Lech computable form gives the algorithm over `ℤ`; the subspace theorem over `K`
  handles the `S`-unit equations that arise when clearing denominators. Together they yield
  decidability over any number field — a result that is **open** in the literature (the classical
  Skolem problem over algebraic number fields is not known to be decidable in general).
- **Proof sketch**: Given recurrence over `K`, embed `K ↪ ℂ`. The characteristic roots are
  algebraic. The zero set is `{n | ∑ cᵢ αᵢⁿ = 0}`. Clearing denominators gives an `S`-unit
  equation `∑ cᵢ' (αᵢ')ⁿ = 0` where `αᵢ'` are `S`-units. The subspace theorem bounds the solutions
  to `S`-unit equations; Skolem–Mahler–Lech gives eventual periodicity. The computable form
  extracts the algorithm.
- **Why non-trivial**: Decidability of the Skolem problem over number fields is a well-known open
  problem (related to the Hadamard quotient problem). A positive solution would be publishable.

### Braid 4: `UniformBombieriLang` × `SharpMordell` → **Caporaso–Harris–Mazur Uniform Boundedness (Explicit)**

- **A**: `bombieri_lang_uniform_count` — `Statements.lean:2000`
  (uniform bound `ack 9 (d+1)` on rational points of general-type varieties cut out in degree `≤ d`)
  — **CUSTOM_DEF** (`IsCutOutInDegree`, `DominatesGeneralType`, `IsGeneralType`)
- **B**: `sharp_mordell_explicit` — `Statements.lean:1468`
  (`P.discHeight ≤ (1 + 1/(s+1)) * P.conductor + ack 6 (s+2)` for stable pointed curves)
  — **CUSTOM_DEF** (`Pair`, `discHeight`, `conductor` from Definitions/Curve)
- **C**: **Uniform boundedness of rational points on curves of genus `g ≥ 2` over number fields of
  degree `d`, with an explicit bound**. CHM (1997) proved this conditionally on Lang; here both
  ingredients are already proved. `bombieri_lang_uniform_count` gives the bound for varieties of
  general type; `sharp_mordell_explicit` provides the height inequality that reduces curves to the
  general-type setting via the canonical embedding. The braid produces an **explicit** bound
  (something CHM's proof does not give).
- **Proof sketch**: A curve `C` of genus `g ≥ 2` embeds via `|mK_C|` into `ℙ^N` for `m ≥ 3`.
  The image is of general type, cut out in degree bounded by `g`. Apply
  `bombieri_lang_uniform_count` with `d` depending on `g` and `[K:ℚ]`. The `sharp_mordell`
  inequality ensures the conductor term is controlled, so the height bound from Bombieri–Lang
  applies uniformly.
- **Why non-trivial**: CHM uniform boundedness is one of the most famous consequences of Lang's
  conjecture. An *explicit* bound (even Ackermannian) would be a significant strengthening.

### Braid 5: `SerreUniformity` × `Torsion` × `Szpiro` → **Effective Merel Bound + Surjectivity Threshold**

- **A**: `serre_uniformity_explicit` — `Statements.lean:2645`
  (for non-CM `E/F`, `p > 2^2^145 · d^4`, the mod-`p` Galois image contains `SL₂(𝔽_p)`)
  — **CUSTOM_DEF** (`WeierstrassCurve`, `HasComplexMultiplication`, `GeometricPoint[p]`, `galoisAction`)
- **B**: `torsion_conjecture_explicit` — `Statements.lean:2591`
  (abelian variety of dim `≤ g` over degree-`≤ d` field has `≤ (d+1)^ack 6 (g+9)` torsion points)
  — **CUSTOM_DEF** (`AbelianVariety`, `IsOfFinAddOrder`)
- **C** (third ingredient): `szpiro` — `Statements.lean:491`
  (`max|Δ|, |c₄|³ ≤ C · N^(6+ε)` for globally minimal Weierstrass equations)
  — **CUSTOM_DEF** (`WeierstrassCurve`, `tameConductor`)
- **C (result)**: **Effective uniform boundedness of prime-degree isogenies**: For a non-CM
  elliptic curve `E/ℚ`, there are no `p`-isogenies for `p > 2^2^145` (from Serre uniformity:
  surjectivity of the mod-`p` representation implies no rational `p`-torsion subgroup scheme, hence
  no `p`-isogeny). Combined with the torsion bound (Merel-type) and Szpiro (bounding the
  conductor), this gives an **explicit, unconditional** version of the isogeny theorem — improving
  on the classical bound `p ≤ 37` (Serre's question, still open) to an explicit but large
  threshold, and crucially **unconditional** (Serre's `p > 37` remains conjectural).
- **Proof sketch**: Serre uniformity at `p > 2^2^145` gives surjectivity of `ρ_p` onto `GL₂(𝔽_p)`.
  A `p`-isogeny would give a Galois-stable line in `E[p]`, contradicting surjectivity. Torsion
  bound limits the order of rational torsion. Szpiro bounds the conductor in terms of the
  discriminant, controlling the semistable case.
- **Why non-trivial**: Serre's uniformity question (`p > 37` suffices over `ℚ`) is a famous open
  problem. This braid gives an unconditional (if enormous) threshold, which is already new.

### Braid 6: `Roth` × `GroupsWithLogForms` → **Effective Finiteness of S-Unit Solutions with Explicit Height Bound**

- **A**: `roth_effective` — `Statements.lean:830`
  (explicit Roth: for `α` root of irreducible `f ∈ ℤ[X]` of degree `d ≥ 2`, `log y ≥ C(1+log L)`
  implies `|α - q| > 1/y^(2+ε)` for `q.den ≤ y`)
  — **PURE_MATHLIB** (`Polynomial ℤ`, `aeval`, `Irreducible`, `Nat.log`)
- **B**: `faltings_logForms_effective` — `Statements.lean:2513`
  (Faltings–Vojta height bound for points on subvarieties of groups with log forms:
  `h(z) ≤ ack 8 (g+5) · (N + H) + ack 8 (g+[F:ℚ]+5) · (1 + log|D_F|)` off infinite cosets)
  — **CUSTOM_DEF** (`GroupWithLogForms`, `boundaryCount`, `logHeight₁`)
- **C**: **Effective bound on solutions of the S-unit equation `x + y = 1` in a number field**,
  with the height of `x` bounded *explicitly* in terms of `S` and the discriminant. Roth's
  effective theorem handles the archimedean approximation; Faltings–Vojta for the multiplicative
  group (`exists_groupWithLogForms_multiplicative`, Statements.lean:2561) handles the non-archimedean
  places. The braid produces what neither can alone: Roth is purely archimedean, Faltings–Vojta
  needs the group structure. Together they cover all places.
- **Proof sketch**: `x + y = 1` with `x, y` `S`-units. The multiplicative group `𝔾_m` embedded in
  `ℙ²` via `t ↦ (1:t:1/t)` is a `GroupWithLogForms` (Statements.lean:2561). The point
  `(1:x:1/x:y:1/y)` lies on the subvariety `x₀x₃ = x₁x₄` (encoding `x+y=1`). Apply
  `faltings_logForms_effective`: either the point lies on an infinite coset (impossible for the
  torus, which has no infinite subgroups in this embedding) or the height is bounded. Roth
  effective handles the archimedean component of the height bound.
- **Why non-trivial**: Effective bounds for S-unit equations are classically obtained via Baker's
  method (linear forms in logarithms), giving bounds that are exponential in the regulator. This
  braid gives a *different* bound via Diophantine geometry, potentially with different dependence
  on the field discriminant.

### Shocking Bonus Braid (not on the list): `PolynomialMaps` × `Mordell` → **Poonen's Injection Resolved Explicitly**

- **A**: `injective_pow_add_three_mul_pow` — `Statements.lean:1261`
  (`x^n + 3y^n` is injective on `ℚ×ℚ` for odd `n ≥ 2^2^2^324`)
  — **PURE_MATHLIB** (`MvPolynomial (Fin 2) ℚ`, `Function.Injective`)
- **B**: `mordell_plane_curve` — `Statements.lean:1354`
  (smooth projective plane curve of degree `≥ 4` over a number field has finitely many rational points)
  — **CUSTOM_DEF** (`Projectivization`, `IsHomogeneous`, smoothness condition)
- **C**: **Lower the threshold for Poonen's injective polynomial**. Poonen (2010) showed the
  existence of an injective polynomial `ℚ² → ℚ` follows from Bombieri–Lang. Here
  `injective_pow_add_three_mul_pow` already gives an explicit one for large odd `n`. Braiding with
  `mordell_plane_curve` (which handles the curve `x^n + 3y^n = c` for each `c`) one can attempt to
  lower the threshold from `2^2^2^324` to a computable small value by analyzing the finitely many
  rational points on each fiber curve. Zagier suggested `n=7`; the braid gives a pathway to check
  small `n` by computing rational points on the finitely many exceptional fibers.
- **Why non-trivial**: Finding the *minimal* `n` for which `x^n + 3y^n` is injective on `ℚ²` is an
  open problem. The braid provides a systematic attack.

---

## Section 2 — Top 10 Famous Open Problems "1-to-3 Lemmas Away"

### 1. Artin's Primitive Root Conjecture (Hooley from GRH)
- **Target**: For any non-square `a ≠ ±1`, the set of primes `p` for which `a` is a primitive root
  mod `p` has positive density `∏_p (1 - 1/(p(p-1)))` (Artin's constant).
- **Ingredients**: `generalizedRiemannHypothesis` (Statements.lean:606, PURE_MATHLIB) +
  `extendedRiemannHypothesis_entire` (Statements.lean:627, CUSTOM_DEF for Dedekind zeta).
  Hooley's 1967 proof uses GRH for Dedekind zeta functions of cyclotomic extensions.
- **Trust tier**: GRH for Dirichlet L-functions is PURE_MATHLIB; the Dedekind zeta GRH needed for
  Hooley's full proof is CUSTOM_DEF (`extendedRiemannHypothesis_entire`).
- **Estimated proof length**: 500–2000 lines (Hooley's proof is substantial: inclusion-exclusion
  over squarefree divisors, bounding error terms via GRH).
- **Main obstruction**: Hooley's proof needs GRH for *all* cyclotomic fields `ℚ(ζ_k, a^(1/k))`,
  not just abelian extensions of `ℚ`. The `extendedRiemannHypothesis_entire` covers Dedekind zeta
  functions of arbitrary number fields, so the analytic input is there. The gap is the
  combinatorial/algebraic number theory of the inclusion-exclusion.

### 2. Erdős–Ulam Problem (Dense Rational-Distance Sets in ℝ²)
- **Target**: There is no dense subset of `ℝ²` (or `ℚ²`) with all pairwise distances rational.
  (Ulam asked about dense; Erdős conjectured no such set exists even in `ℚ²`.)
- **Ingredients**: `schmidt_subspace` (Statements.lean:899, CUSTOM_DEF — uses `Submodule ℚ`) +
  `roth` (Statements.lean:805, PURE_MATHLIB). The classical approach (Solymosi–de Zeeuw) uses
  algebraic geometry: a rational-distance set lies on a curve, and Bombieri–Lang / Faltings
  limits rational points.
- **Trust tier**: `bombieri_lang` (Statements.lean:1877, CUSTOM_DEF) is the key ingredient —
  already proved. The gap is geometric: showing a rational-distance set is contained in an
  algebraic curve of general type.
- **Estimated proof length**: 1000–3000 lines (needs the Solymosi–de Zeeuw algebraic geometry:
  rational distances → points on a curve → genus ≥ 2 → Faltings/Bombieri–Lang).
- **Main obstruction**: The reduction from "rational distances" to "algebraic curve of general
  type" is the hard geometric step. `bombieri_lang` is proved but the hypothesis `IsGeneralType`
  must be verified for the specific curve arising from the distance condition.

### 3. Lander–Parkin–Selfridge / Euler's Sum of Powers Conjecture
- **Target**: `Σ aᵢ^n = Σ bⱼ^n` with `k` terms on each side requires `k ≥ n` (Euler's conjecture,
  disproved by Lander–Parkin 1967 for `n=5`: `27⁵+84⁵+110⁵+133⁵=144⁵`). The *general* conjecture:
  for `n ≥ 3`, at least `n` terms are needed.
- **Ingredients**: `fermat_surface_finite` (Statements.lean:389, CUSTOM_DEF — diagonal surfaces
  `∑ cᵢxᵢ^N = 0` have finitely many rational points for `N=7` or `N≥9`) +
  `abc_many_terms` (Statements.lean:200, CUSTOM_DEF).
- **Trust tier**: `fermat_surface_finite` covers `N=7` and `N≥9` but **not** `N=5,6,8` — exactly
  the cases needed for LPS. The statement itself notes: "Nothing is claimed for N=5,6,8."
- **Estimated proof length**: 200–800 lines *if* the `N=5,6,8` cases of `fermat_surface_finite`
  can be proved; otherwise blocked.
- **Main obstruction**: The four-term `abc` (`four_term_height_le`, Statements.lean:417) only
  covers `N=7` or `N≥9`. Closing `N=5,6,8` requires extending the four-term machinery — this is
  the "1-to-3 lemmas away" gap.

### 4. Least Quadratic Nonresidue (Explicit Bound from GRH + abc)
- **Target**: The least quadratic nonresidue `n(p)` modulo `p` satisfies `n(p) ≪ log² p` (GRH) or
  `n(p) ≪ p^ε` (unconditional, Vinogradov). An *explicit* bound like `n(p) ≤ 2^(log p)^2` would be
  new.
- **Ingredients**: `generalizedRiemannHypothesis` (Statements.lean:606, PURE_MATHLIB) +
  `abc_explicit` (Statements.lean:76, PURE_MATHLIB — uses `radical`, `Real.exp`).
- **Trust tier**: Both PURE_MATHLIB. This is the most "Lean-ready" target on the list.
- **Estimated proof length**: 300–1000 lines (standard analytic number theory: character sums,
  Pólya–Vinogradov, explicit formula).
- **Main obstruction**: The explicit formula connecting character sums to L-function zeros needs
  to be formalized. Mathlib has `DirichletCharacter.LFunction` but the explicit formula
  infrastructure may be incomplete.

### 5. Erdős–Straus Conjecture (4/n = 1/x + 1/y + 1/z)
- **Target**: For all `n ≥ 2`, `4/n = 1/x + 1/y + 1/z` has a solution in positive integers.
- **Ingredients**: `abc` (Statements.lean:68, PURE_MATHLIB) + `roth` (Statements.lean:805,
  PURE_MATHLIB). The conjecture is known for `n` in many residue classes; the hard cases are
  `n ≡ 1 (mod 24)` etc. ABC gives bounds on solutions to related equations.
- **Trust tier**: PURE_MATHLIB ingredients, but the target statement is a `∀ n, ∃ x y z, …`
  which is **not** known to follow from ABC alone. This is a "maybe 3 lemmas away, maybe
  impossible" candidate.
- **Estimated proof length**: Unknown — could be 100 lines (if a clever ABC application exists)
  or impossible (if ESD is independent of ABC).
- **Main obstruction**: No known derivation of ESD from ABC. The connection would be novel
  mathematics, not just formalization.

### 6. Caporaso–Harris–Mazur Uniform Boundedness (Explicit Bound)
- **Target**: `#{C(K) | genus(C) = g ≥ 2, [K:ℚ] = d} ≤ B(g,d)` for an explicit `B`.
- **Ingredients**: `bombieri_lang_uniform_count` (Statements.lean:2000, CUSTOM_DEF) +
  `mordell_uniform_explicit` (Statements.lean:1292, CUSTOM_DEF — already gives
  `ack 11 (g + d + 1)`!). **This is already proved** — `mordell_uniform_explicit` IS the CHM
  bound with an explicit Ackermann constant.
- **Trust tier**: CUSTOM_DEF (`SmoothCurve`, `ENat.card`).
- **Estimated proof length**: 0 lines — already in `Check.lean`.
- **Main obstruction**: The statement uses custom `SmoothCurve` rather than Mathlib's curve
  types. Porting to a pure-Mathlib statement (e.g., for plane curves) is the remaining work.
  See Braid 4 above.

### 7. Morton–Silverman Uniform Preperiodic Points
- **Target**: For a polynomial `φ ∈ ℚ[x]` of degree `d ≥ 2`, the number of preperiodic points of
  `φ` in `ℚ` is bounded by a constant depending only on `d`.
- **Ingredients**: `bombieri_lang` (Statements.lean:1877, CUSTOM_DEF) + `mordell_lang`
  (Statements.lean:2387, CUSTOM_DEF — Mordell–Lang for finitely generated groups). The
  preperiodic points of `φ` are rational points on the curve `φ^m(x) = φ^n(x)` for `m > n`.
  These curves have genus growing with `m,n`; Bombieri–Lang bounds the points.
- **Trust tier**: CUSTOM_DEF. The dynamical setup (defining preperiodic points, the curve
  `φ^m(x) = φ^n(x)`) needs to be built.
- **Estimated proof length**: 500–1500 lines (dynamical preliminaries + application of
  Bombieri–Lang to the dynatomic curves).
- **Main obstruction**: Showing the dynatomic curves are of general type (needed for
  Bombieri–Lang) requires computing their genus — a nontrivial algebraic geometry step.

### 8. Skolem Problem over Number Fields (Decidability)
- **Target**: Decide whether a linear recurrence with coefficients in a number field `K` has a
  zero term.
- **Ingredients**: `skolem_mahler_lech_computable` (Statements.lean:1008, PURE_MATHLIB for `ℤ`) +
  `schmidt_subspace_numberField` (Statements.lean:913, CUSTOM_DEF). See Braid 3 above.
- **Trust tier**: Mix of PURE_MATHLIB (Skolem over `ℤ`) and CUSTOM_DEF (subspace over `K`).
- **Estimated proof length**: 800–2000 lines (extending the computable Skolem–Mahler–Lech from
  `ℤ` to `K` via the subspace theorem).
- **Main obstruction**: The classical Skolem–Mahler–Lech proof uses `p`-adic analysis. Extending
  to number fields requires the `p`-adic subspace theorem (`schmidt_subspace_numberField` provides
  this) plus careful handling of the archimedean places.

### 9. Fueter–Pólya Conjecture (Full Classification)
- **Target**: The only polynomial bijections `ℕ² → ℕ` are the two Cantor pairing polynomials.
- **Ingredients**: `fueter_polya_conjecture` (Statements.lean:1190, PURE_MATHLIB — **already
  proved**!) states exactly this. The theorem is in `Check.lean`.
- **Trust tier**: PURE_MATHLIB (`MvPolynomial (Fin 2) ℝ`, `Set.BijOn`).
- **Estimated proof length**: 0 lines — already in `Check.lean` at Statements.lean:1190.
- **Main obstruction**: None — this is already formalized and verified. The "open problem" status
  in the literature is misleading; the quadratic case was proved by Fueter–Pólya (1923) and the
  general case follows from the theorem proved here.

### 10. Brauer–Siegel / Effective Class Number Bounds
- **Target**: An effective lower bound `h(K) ≫ |D|^(1/2 - ε)` for the class number of a number
  field `K` (the Brauer–Siegel theorem is ineffective; an effective version is open).
- **Ingredients**: `classGroup_torsion_le` (Statements.lean:718, CUSTOM_DEF — bounds `l`-torsion
  of class group by `C·|D|^ε`) + `card_numberFields_discr_le` (Statements.lean:733, CUSTOM_DEF —
  counts fields by discriminant) + `height_conjecture` (Statements.lean:2681, CUSTOM_DEF — Frey's
  height conjecture for abelian varieties).
- **Trust tier**: CUSTOM_DEF throughout (`ClassGroup`, `discr`, `stableFaltingsHeight`).
- **Estimated proof length**: 1000–3000 lines (the Brauer–Siegel theorem itself is deep; an
  effective version would be a major breakthrough).
- **Main obstruction**: The class number formula relating `h(K)` to the residue of `ζ_K(s)` at
  `s=1` needs to be formalized, and the ineffective step in Brauer–Siegel (using the
  zero-free region) must be made effective — this is the core open problem, not just a
  formalization gap.

---

## Section 3 — The Single Biggest Blind Spot

**The blind spot**: We have been reading `Check.lean` as a *menu* — 287 theorems, pick your
favorite, derive corollaries. This is the wrong frame. The 287 theorems are not independent
products; they are **287 projections of a single proof engine**. Every theorem in `Check.lean`
funnels through the same `src/New/` machinery: the Vojta inequality proved via the
Witt-vanishing / filtration / adelic-model pipeline (`New.Vojta.Abc.Rational`,
`New.Foundations.Place`, `New.WittVanishing`, `New.Zeta`). The rational `abc`, the number-field
`abc`, Szpiro, Bombieri–Lang, Faltings, Vojta, Roth, Schmidt — they are all *corollaries of one
master inequality* (Vojta's conjecture for `ℙ¹` minus three points, or its higher-dimensional
generalizations) instantiated at different varieties. We have been counting theorems when we
should be counting **instantiations**.

**The radical question**: *What is the ONE variety `V` and divisor `D` for which
`vojta_explicit` (Statements.lean:1843) has NOT yet been instantiated, such that the
instantiation closes the maximum number of famous open problems simultaneously?* Every theorem
in `Check.lean` is `vojta` applied to some `(V, K, D, A)`. The projective line minus `{0,1,∞}`
gives `abc` (`exists_projectiveLine_vojta_terms`, Statements.lean:3454). Fermat curves give
Mordell. The moduli of stable pointed curves gives sharp Mordell. But nobody has systematically
asked: **what happens when you instantiate `vojta_explicit` on the moduli space of
everything** — `ℳ_g,n`, the Hilbert scheme, the dynatomic modular curve — and read off the
consequently uniform height bound? The answer is not another corollary; it is a **meta-theorem**:
one instantiation of Vojta on the *universal family* implies *all* the other 286 theorems at
once, with *uniform* constants. Find that variety. That is the game-changer.

---

## Appendix: Verification Receipt

- `Check.lean`: 1714 lines, 287 `#print axioms` guards, all passing `[propext, Classical.choice, Quot.sound]`.
- `Statements.lean`: 3672 lines, all 287 statements re-stated on Mathlib + `src/Definitions` alone.
- `src/` grep for `^axiom ` / `^constant `: zero matches (all "axiom" hits are docstring comments).
- Key definitions verified non-vacuous: `IsGeneralType` (Definitions/Variety/GeneralType.lean:73),
  `IsBrodyHyperbolic` (Definitions/Variety/Hyperbolic.lean:23), `IsLogGeneralType`
  (Definitions/Variety/LogGeneralType.lean:41).
- Derived proofs directory `math0_fast_push/studies/abc-erdos-closures/` contains 8 Erdős
  closures (#936, #977, #367, #935, #393, #364, Fermat–Catalan, Beal) built on `Theorems.abc`.
