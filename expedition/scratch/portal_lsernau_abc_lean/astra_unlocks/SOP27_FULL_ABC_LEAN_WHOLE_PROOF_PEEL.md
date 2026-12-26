# SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Layer-Peeling Treatise
## Across the Entire `lsernau/abc-lean` Proof Architecture (PI Directive LPI-148)

**Repo:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (`lsernau/abc-lean` @ `6b1a33c`, Lean 4.36.0 + Mathlib fc4f59e5)
**Scope:** 2,515 `.lean` files / 559,279 lines / 26,533 theorems — synthesized from verified architectural maps, not re-read file-by-file.
**Laws honoured:** Law 2 (verbatim citations), Law 3 (statement/definition interface audit), Law 4 (zero metaphysics — every "why" stops at mathematical/information-theoretic bedrock), Law 5 (Stage A→B bare-operator distillation, zero vocabulary smuggling), SOP-27 (recursive peel L0→L5 + future-back inversion).
**Primary syntheses absorbed:** `ENGINE_DISSECTION_AND_SOP27.md`, `REPORT_FULL_EXCAVATION.md`, `ALPOGE_REMARK_AND_CONVERGENCES.md`, `astra_unlocks/SOP27_WHY_PEEL_LPI144_ABC_UNLOCKS.md`, `astra_unlocks/ASTRA_FRONTIER_UNLOCK_REPORT.md`, `astra_unlocks/FC_ABC_CLOSABLE_SUMMARY.md` + `FC_ABC_CLOSABLE_CATALOG.md`, `astra_unlocks/WAVE4_SUMMARY.md`.

---

## ARCHITECTURE MAP (16-Step Proof Chain)

```
Step 1  Seed              → src/New/Seed/Main.lean:116          (hasNonTreeFunctional)
Step 2  Geodesic          → src/New/Model/Geodesic/Main.lean     (exists_obeysLiouville)
Step 3  Gaussian model    → src/New/Model/Gaussian/Main.lean     (LocalLogVolumeFamily.nonempty)
Step 4  Adelic model      → src/New/Model/Adelic/Main.lean       (AdelicModel.nonempty)
Step 5  Digits            → src/New/ModP/SpectralMeasure/Main.lean (exists_spectralMeasure)
Step 6a Lift              → src/New/Lift/FullNorm/Main.lean      (HasFullNorm.reduce_digitPoint)
Step 6b Fraction height   → src/New/WittVanishing/FractionHeight/Basic.lean
Step 7  Castelnuovo-Severi→ src/New/Zeta/CastelnuovoSeveri.lean  (exists_castelnuovoSeveri)
Step 8  Witt vanishing    → src/New/WittVanishing/Main.lean:166  (Atlas.exists_vanishingChain)
Steps 9–16                → Vojta/GeneralType/Abelian/Shimura/Period → ZilberPink, Faltings, etc.

RH path:   1→2→3→4→5→6a→7 → New.Zeta.RiemannHypothesis.Main:35 → Theorems.Riemann:22
abc path:  1→2→3→4→5→6a→6b→8 → New.Vojta.Abc.SlopeOne:175 → Rational.lean:53 → Theorems.Abc:21
```

---

# PILLAR I — `Seed`: Strassen Asymptotic Spectrum + Pratt Shellsort Cantor Diagonalization

## L0 (Statement)

**File:** `repo/src/New/Seed/Main.lean:116-119` (verbatim):
```lean
theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)
```

**Definition** (`repo/src/New/Seed/Tensor/Functional.lean:352-356`):
```lean
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3
```

A `Functional` (`Functional.lean:140-145`) is a real-valued `F ≥ 0` on `TensorClass K P` that is multiplicative under Kronecker product (`F(a ⊗ b) = F a * F b`, `F 0 = 1`) and asymptotically monotone for Strassen's asymptotic restriction `≼`. The wire metric `F.dist p q` (`Functional.lean:194`) is `logb 2 (F.comap ![p,q] (ghz Bool))` — the value on the `m×m` identity matrix with legs at `p,q` is `m^(F.dist p q)`. The four-point condition says: for any 4 points, the largest of the three sums `d(0,1)+d(2,3)`, `d(0,2)+d(1,3)`, `d(0,3)+d(1,2)` occurs at least twice. Tree metrics satisfy this. `HasNonTreeFunctional` says some functional violates it.

## L1 — Why does a non-tree functional exist at all?

The proof is by contradiction via **Cantor diagonalization**. Assume no functional breaks the four-point condition (`¬ HasNonTreeFunctional K`). Then (`Main.lean:95`, `reducesVertices_of_not_hasNonTreeFunctional`): for any `g ≥ 2`, planar vertex models (`DiscModel`) can have their vertex count divided by `g^l` while size grows by `16^l`, with values modulo 1 changing by `≤ 2^(-V)`. The diagonalization (`Seed/Diagonalization/NoVertexReduction.lean`) constructs a "ring of nodes" — `2^k` processors each holding one row of a table. A circuit evaluates a model given by its table and adds `1/4`. Two reductions are needed:
```
Φ —reduce→ 𝒬₁ —add 1/4→ Ψ —reduce→ 𝒬₂
```
- `Φ` lists `long` entries; `Φ(𝒬₂) = x₂ + 1/4`
- First reduction: `x₁` within `1/8` of `Φ(𝒬₂) = x₂ + 1/4`
- `Ψ` lists `short` entries; `Ψ(𝒬₂) = x₁ + 1/4`
- Second reduction: `x₂` within `1/8` of `Ψ(𝒬₂) = x₁ + 1/4`
- This gives `|x₁ - x₂ - 1/4| ≤ 1/8` and `|x₂ - x₁ - 1/4| ≤ 1/8`, **absurd modulo 1**.

Therefore `exists_not_reducesVertices`: for some `g`, vertex reduction fails — contradicting the assumption. Hence `HasNonTreeFunctional K`.

## L2 — Where does Pratt's Shellsort enter?

**File:** `repo/src/Lib/Circuit/Shellsort.lean:1-217`

Pratt's Shellsort is used in `Lib.Circuit.Sort` to **test that two multisets are equal** — needed in the diagonalization to verify that the "ring of nodes" correctly computes sorted lists of sites. The key theorem:
```lean
theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
```
This is a **sorting network**: a fixed sequence of `≤ t²` compare-exchange passes at distances `2^a * 3^e` that sorts any row of `≤ 2^t` entries. In the Seed diagonal argument, nodes must sort their lists of sites to check edge matching; Shellsort provides a *fixed* (data-independent) sequence of passes that processors on a ring can execute in lockstep. Shellsort is a **combinatorial tool inside the diagonalization** — infrastructure for the Cantor-style self-reference, not part of the mathematical content (tensor functionals, metrics).

## L3 — Why planar tensor networks specifically?

The four-point condition is about metrics on 4 points. Planar graphs with 4 external legs are the **minimal combinatorial object** where tree vs. non-tree metrics differ. The diagonal argument needs a notion of "circuit size" (vertex count) that can be self-referentially evaluated — planar disc models (`DiscModel`) with bounded degree provide a finite, countable model where "compression" (vertex reduction) can be formalized and diagonalized against. The partition function of a planar tensor network is exactly the sum over graphs of products of site entries — the same object studied in statistical mechanics and quantum information.

## L4 — Why can't we construct a non-tree functional directly?

The space of all functionals on `TensorClass (𝓞 K) (Fin 4)` is huge and not explicitly constructible — it involves asymptotic restriction preorders over all tensor powers. The diagonal argument proves *existence without construction*: if all functionals were tree-like, planar graph counts could be compressed beyond what a Cantor-style self-reference allows. This is a **complexity-theoretic lower bound** imported into metric geometry: the number of vertices plays the role of running time, bits on edges play word length.

## L5 — Bedrock (mathematical/information-theoretic, zero metaphysics)

The four-point condition for tree metrics is a **concrete combinatorial fact**: for any tree metric `d` on 4 points, `max(d(0,1)+d(2,3), d(0,2)+d(1,3), d(0,3)+d(1,2))` is attained at least twice. This is equivalent to: the metric `d` can be realized as distances in a weighted tree. The violation `d(0,2)+d(1,3) > max(d(0,1)+d(2,3), d(0,3)+d(1,2))` means the "diagonal" pairing strictly dominates both "side" pairings — geometrically, the four points cannot be embedded in any tree. The Cantor diagonal argument is a **finite self-reference**: a circuit that takes its own description as input and adds `1/4` modulo 1 creates an inconsistency `|x - x - 1/4| ≤ 1/8` which is false in `ℝ/ℤ`. This is the same logical structure as the time hierarchy theorem in complexity theory.

**The bare operator (Stage A → B):**
- **Stage A (Seed-internal):** `hasNonTreeFunctional` — existence of `F : Functional (𝓞 K) (Fin 4)` with `F.dist 0 2 + F.dist 1 3 > max(F.dist 0 1 + F.dist 2 3, F.dist 0 3 + F.dist 1 2)`, proved by Cantor diagonalization on planar tensor networks with Shellsort multiset verification.
- **Stage B (bare form for `Foundation-0/math0`):** *In any symmetric monoidal category with a Strassen asymptotic restriction preorder `≼` and monotone functionals: if the catalytic cone of the square-routing tensor strictly contains its diagonal, then there exists a monotone functional separating the diagonal from the horizontal+vertical routings. The four-point condition on the induced wire metric is the concrete inequality `d(0,2)+d(1,3) > max(d(0,1)+d(2,3), d(0,3)+d(1,2))`.*

**Braid with `Foundation-0/math0`:**
- `StrassenPositivstellensatz` (math0): formalizes the cone/Positivstellensatz side — characterization of catalytic domination by all monotone functionals.
- `PQ07TightMoves.lean` (math0): `finite_power_tight_moves` refines `finite_power_catalytic_positivstellensatz` with equality moves receiving independent natural multiplicities (via `withTight` packing into `Fin (m + 2k)`).
- `SeedCatalytic.lean` (abc-lean): `tight_catalytic_iff` (duality characterization with tight constraints) and `catalytic_square_obstruction` (using `hasNonTreeFunctional` to construct an explicit separating functional `F` such that `¬ (n•diagonalPair + c, 0) ≼ {(n•horizontalPair + c, 0), (n•verticalPair + c, 0)}` for all `n > 0` and catalysts `c` with `F c > 0`).
- **The bridge:** tight moves (Seed) and equality moves (math0) are the **same object** — boundary points of the catalytic cone where the supporting functional is forced to equality — seen from the duality side and the Positivstellensatz side. The square obstruction *is* the non-tree functional as separating hyperplane.

## Future-Back Inversion (Pillar I)

Standing in a solved future where asymptotic tensor functionals are native tools in number theory, the following current defaults look obsolete:

1. **Constructing number-theoretic objects via diagonalization.** Today we prove existence of non-tree functionals by Cantor diagonalization against vertex reduction (50+ files). In the future, one simply *writes down* the functional — e.g., via a specific tensor and its asymptotic rank — and verifies the four-point violation by direct computation. The entire `Seed/` folder (30+ files) collapses to a single explicit construction.

2. **Circuit complexity as a proof technique in number theory.** Today, Shellsort sorting networks and ring-of-processors diagonalization are imported from complexity theory into metric geometry. In the future, this cross-pollination is so standard that "prove existence by diagonalizing against compression" is a named technique in the number theorist's toolkit, alongside the probabilistic method and the circle method.

3. **The four-point condition as a deep theorem.** Today, `HasNonTreeFunctional` is a surprising result requiring a 50-file proof. In the future, it is a routine exercise: "exhibit a tensor whose asymptotic rank function violates the tree metric condition on 4 points."

**Kill-gate for the future-back inversion:** Produce a Lean definition of `F : Functional (𝓞 ℚ) (Fin 4)` with a proof that `F.dist 0 2 + F.dist 1 3 > max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2)` by direct computation (no diagonalization). If such an explicit construction exists, the Seed diagonalization architecture is obsoleted.

---

# PILLAR II — `CastelnuovoSeveri` → `RiemannHypothesis` & `GRH`

## L0 (Statement)

**File:** `repo/src/New/Zeta/CastelnuovoSeveri.lean:130-173` (verbatim):
```lean
theorem exists_castelnuovoSeveri :
    ∃ q ≥ (2 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧ ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (T : Ladder Gal(L/ℚ) N q) (h : Fin N → ℝ), (∀ i, 0 < h i) →
        primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoids h) ≤
          T.degreeProduct h + C * T.errorTerm h := by
```

**Mathematical content:** For a Galois number field `L ∋ √-1` with group `G`, let `Λ_σ(m)` be von Mangoldt's function for prime powers with Frobenius `σ`. The inequality bounds a sum over primes (the "prime side") by a product of two integrals (the "degree product") plus an error term — the analogue of Weil's `D·D ≤ 2d₁d₂` in his proof of RH for curves over finite fields.

**From Castelnuovo-Severi to RH** (`repo/src/New/Zeta/RiemannHypothesis/Main.lean:35-39`):
```lean
theorem NumberField.riemannHypothesis (K : Type) [Field K] [NumberField K] :
    RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  obtain ⟨q, hq, Q, hQ, bound⟩ := ExplicitFormula.exists_hasLadderBound L
  exact .of_hasOneSidedPrimeBound i (bound.hasOneSidedPrimeBound hq hQ)
```

Chain: embed `K` in Galois `L ∋ √-1` → `exists_castelnuovoSeveri` gives `exists_hasLadderBound` → `hasOneSidedPrimeBound` (error `e_σ(u) ≤ C u`) → `RiemannHypothesis.of_hasOneSidedPrimeBound` (Bombieri's trick: upper bounds suffice; Landau's lemma: Laplace transform converges for `re s > 1/2`; average against permutation character → `ζ_K`; Mellin transform has no zero in `0 < re s < 1`; no zeros with `re s ≥ 1` by Mertens; functional equation reflects).

**Final theorem** (`repo/src/Theorems/Riemann.lean:22-28`):
```lean
theorem riemannHypothesis : _root_.RiemannHypothesis := by
  intro s zero nontrivial ne_one
  have pos : 0 < s.re := lt_of_not_ge fun le ↦
    nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
  exact Bridge.re_eq_half_of_LFunction_eq_zero (N := 1) 1 pos ne_one
    (by rwa [DirichletCharacter.LFunction_modOne_eq])
```

## L1 — Why does height-based digit orthogonality replace Stepanov differentiation?

The classical barrier (from Alpöge's remark.pdf): **Stepanov's method** (function-field RH) uses a divisor *with multiplicity* — high-order vanishing obtained by differentiation. Over `ℤ`, "multiplicity is hard to find… corresponding to something like differentiating whole numbers." There is no invariant derivation on `ℤ`.

The engine's bypass: instead of constructing an auxiliary polynomial with high-order zeros (Stepanov), build a **digit point** `y_i` from windows of a random vector `V` over `𝓞_L`, then:
- **Upper-bound** its height by `z ∫ f dμ` (archimedean bound, `HeightUpperBound.Main`)
- **Lower-bound** by local gains at primes `𝔭` (non-archimedean intersection numbers, `LocalGain`)

The "multiplicity" is replaced by **orthogonality of digits at different places that coincide after reduction mod `𝔭`** (`FixedPrime.Main`): digits at `(τ, pμ)` and `(cτ, μ)` are orthogonal over `L` but coincide at `𝔭`. For `V` uniform on `[0,p²)`, one digit gives a point orthogonal to `𝓘(V mod p)` over `L` and equal after reduction at `𝔭`.

## L2 — Where does `Seed` enter `CastelnuovoSeveri`?

`Seed` (Step 1) produces a non-tree functional whose wire metric violates the four-point condition. Step 2 (Geodesic) **magnifies** this non-tree metric to a normed plane with `ν(t,1) = 1 + t² + o(t²)`. Tree metrics can only give `ν(t,1) = 1 + O(|t|)` (piecewise linear), which lacks the `t²` curvature needed for Gaussian exponents in Step 3. The `t²` curvature is what makes the Gaussian model (Step 3) possible, which feeds the adelic model (Step 4), which provides the height function on digit filtrations that Castelnuovo-Severi bounds from above and below. Without Seed's non-tree functional, there is no `t²` curvature, no Gaussian model, no adelic height — and the entire Castelnuovo-Severi → RH chain collapses.

## L3 — What is the 6-step argument inside Castelnuovo-Severi?

1. **Random vector:** Take `V` over `𝓞_L` of house `≤ exp(z)`. Windows at scale `i` give a *digit point* `y_i`, a limit of filtrations.
2. **Upper bound** (`HeightUpperBound.Main`): `∑ H(y_i) ≤ z ∫ f dμ` — plays `log|τv| ≤ z`.
3. **Lower bound via local gains** (`LocalGain`): Heights are nonnegative and subadditive. At `𝔭` over `p > Q`, the gain is `≥ ∑ ∫ f_τ(p^j μ) f_{c^j τ}(μ) dμ` where `c` is Frobenius. This replaces the Hodge index theorem.
4. **Fixed prime coincidence** (`FixedPrime.Main`): Digits at `(τ, pμ)` and `(cτ, μ)` are orthogonal over `L` but coincide at `𝔭`.
5. **Random vector construction** (`RandomVector`): `V = U + Q^r W` where `U` is uniform modulo each prime power separately. `W` carries digits of entropy `∫ f dμ/μ`.
6. **Index inequality** (`Ladder.primeSide_le_of_nearHeightLEOn`): `B/d + r log Q ∫ f dμ ≤ ∑ H(y_i)`. Compare with upper bound, cancel `r` terms: `B ≤ ∫ f dμ * ∫ f dμ/μ`.

## L4 — Why does this force zeros onto `Re(s) = 1/2`?

The Castelnuovo-Severi inequality gives a **one-sided prime bound**: the error `e_σ(u)` in smoothed prime counts satisfies `e_σ(u) ≤ C u`. By Bombieri's trick, `|e_σ(u)| ≤ 2Cu - e_σ(u)` also has mean `≤ 2Cu`, so upper bounds suffice. Landau's lemma: the Laplace transform of `e^(u/2) e_σ(u)` converges for `re s > 1/2`. Averaging against the permutation character on cosets of `Gal(L/K)` yields `ζ_K`. The Mellin transform `ŵ` has no zero in `0 < re s < 1`, so `ζ_K` has none in `1/2 < re s < 1`. No zeros with `re s ≥ 1` (Mertens). The functional equation reflects `s ↦ 1-s`, forcing all nontrivial zeros onto `Re(s) = 1/2`.

The physical/arithmetic bedrock: **the product formula** `Σ_v log|x|_v = 0` for `x ∈ K^×`, implemented as height nonnegativity + subadditivity + `H(𝓘(Z)) = 0` on the filtration cone. The Castelnuovo-Severi inequality is the analogue of Weil's `D·D ≤ 2d₁d₂` — an intersection inequality on a space of filtrations where the "intersection number" is computed via digit orthogonality at primes.

## L5 — Bedrock

The bedrock is **two concrete facts**:
1. **Digit orthogonality mod `𝔭`:** For a random integer `V` uniform on `[0, p²)`, its base-`p` digits at positions `(τ, pμ)` and `(cτ, μ)` are orthogonal over `L` (they involve disjoint sets of prime powers) but coincide after reduction mod `𝔭` (both are determined by `V mod p`). This is a finite combinatorial fact about base-`p` expansions.
2. **Height as intersection number:** The height `H` on the filtration cone satisfies `H ≥ 0`, `H(x ∔ y) ≤ H(x) + H(y)`, `H(𝓘(Z)) = 0` — these three properties are the *product formula* for this setting, replacing classical `Σ_v log|x|_v = 0`. They are proved from the slope inequality (Step 4, `capacity_bound`) and Hadamard's bound (`bddAbove_boxDeg`).

The Castelnuovo-Severi inequality `B ≤ (∫ f dμ)(∫ f dμ/μ)` is then a concrete inequality between two real numbers derived from these finite facts. No metaphysics — just base-`p` digits, heights, and the product formula.

## Future-Back Inversion (Pillar II)

Standing in a solved future where height-orthogonality is a native tool in analytic number theory, the following conjectures — currently blocked ONLY by missing a height-orthogonality / non-tree functional bridge — would fall:

| Conjecture | Current blocker | Future-back resolution |
|---|---|---|
| **Artin holomorphy** | Need entire Artin L-functions for nontrivial irreducible `ρ` | Height-orthogonality at ramified primes gives the required vanishing; `Theorems.Artin` already in repo |
| **Langlands functoriality** | Need automorphic transfer between groups | Theta-lift chains (Alpöge remark item 8) are height-orthogonality lifts between unitary groups |
| **Lindelöf hypothesis** | Need subconvexity bounds for L-functions on `Re(s)=1/2` | Castelnuovo-Severi error term `C ∑ s_i (h_i)²` sharpened to `o(∑ s_i (h_i)²)` gives Lindelöf |
| **Pair correlation** | Need distribution of zero spacings | Digit orthogonality at distinct primes gives independent contributions → Poisson/pair-correlation statistics |
| **Cohen-Lenstra 5-torsion avg = 2** (`NumberFields` ℓ-torsion vs Cogentic) | Need class group distribution | Height bounds on unramified extensions (via `Corollaries/FieldCount`) + digit orthogonality at split primes → Cohen-Lenstra measure |
| **Dedekind conjecture** (ζ_K/ζ_k entire) | Need relative trace formula | Castelnuovo-Severi for the extension `K/k` directly — but see Law-3 audit: statement #6(a) is false for non-Galois extensions |

**Kill-gate:** For each target, the falsifiable test is: can the Castelnuovo-Severi inequality (or its digit-orthogonality core) be instantiated at the relevant primes to produce the required bound? If yes, the conjecture falls; if no, the obstruction is structural and the future-back inversion does not apply.

---

# PILLAR III — `WittVanishing` → `Abc`, `Fermat`, `Szpiro`, `Mordell`, `Vojta`, `ErdosSzemeredi`

## L0 (Statement)

**File:** `repo/src/New/WittVanishing/Main.lean:166-170` (verbatim):
```lean
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
```

Given an "atlas" (family of charts with multipliers) over `𝓞_F` with large multipliers at a point `x`, for arbitrarily large primes `p` there exists a *vanishing chain*: a Witt vector point over an `𝔽̄_p`-algebra, sets `T_0, T_1, ...` of valuations, and `π: S → 𝔽̄_p` such that any `G` of bounded degree whose poles are cleared on `T_i` is very small on `T_{i+1}` and `π(G) = 0` for `i < s`.

**Model:** Liouville's inequality — an integer divisible by `t^k` and smaller than `t^k` is zero. Here `G` is a polynomial in Witt coordinates mod `p` which play the role of derivatives.

**The abc chain:**
- **Step A** (`AuxiliaryPolynomial.lean:83-107`): `exists_isAuxiliary_two_pow` — for `m = 2^l`, `D = 512(l+3)`, `M = D + 2900`: nonzero polynomial `P` in Witt coordinates `x_0,...,x_m` mod `p` "imitating" `dx^D * x^j` (with `j = 2900`).
- **Step B** (`SlopeOne.lean:75-130`): `exists_imitatesDifferential` — `P` has at most the poles of `dx^D * x^j` in every chart.
- **Step C** (`WittVanishingOnLine.lean:647-693`): `mul_absLogHeight₁_lt_mul_logRadical_add` — `(D-j)h < D(rad + 96h/r)`. With `D = r = 512(l+3)`, `j = 2900`: `r(h-rad) < 2997h ≤ 3000h`.
- **Step D** (`SlopeOne.lean:175-206`): `abc_inequality_slope_one` — `absLogHeight₁ x ≤ (1 + 1/(t+1))·logRadical x + 2^(18t+40)·log(rootDiscr F) + 2^2^(12t+89)·(1+log(finrank ℚ F))^2^(6t+31)`.
- **Step E** (`Rational.lean:53-55`): `le_exp_mul_radical_rpow` — `c ≤ exp(2^2^(12n+89)) · rad(abc)^(1+1/(n+1))`.
- **Step F** (`Theorems/Abc.lean:21-27`): `Theorems.abc` — pure Mathlib statement.

## L1 — Why the two-beam double-exponential bedrock?

The constant `exp(2^(2^(12n+89)))` is the product of **two structural facts**:

**Beam (i): Witt depth compounds multiplicatively (`m = 2^l`).**
The vanishing chain is built over Witt vectors `W_m(𝔽̄_p)`. Each of the `l` chart-composition/round steps in the gluing (`WittVanishing/Gluing`, `OneDenominator/Rounds`) squares or doubles the required Witt depth. After `l` rounds, `m = 2^l`. The atlas size bound must dominate the number of monomials in `m+1` Witt coordinates, which is exponential in `m`. Bedrock: `|W_m(𝔽_p)| = p^m` — a nonzero polynomial in `m+1` Witt coordinates mod `p` of degree `< p` vanishing on all of `W_m(𝔽_p)`-points of a chart must have degree `≥ p^m`.

**Beam (ii): Slope ratio `j/r` decays only linearly in `l`, forcing `l = Ω(n)`.**
The slope inequality gives `(D-j)·h < D·(rad + 96h/r)` with `D = r = 512(l+3)`, `j = 2900`. Rearranged: `h ≤ (1 + (j+96)/r)·rad + threshold`. To achieve slope `1 + 1/(n+1)`, need `r ≥ (j+96)·(n+1)`, i.e., `512(l+3) ≳ 3000(n+1)`, forcing `l ≳ 5.6n`. The imitation order `j` is a fixed constant while the chart cap `r` grows only linearly in `l`.

**Combined:** `threshold = Y^κ` where `Y = sizeBound = bound^(2m+7)` with `bound` linear in `m = 2^l`. So `Y = (poly(l))^(2·2^l+7) = 2^(2^(l+O(log l)))`, and `threshold = Y^(poly(l)) = 2^(2^(Θ(l)))`. With `l = Ω(n)`: `threshold = 2^(2^(Ω(n)))`.

## L2 — Exact origin of `12n + 89`

Trace through `SlopeOne.lean:175-206`:
1. `l` chosen from `t`: `l = 6t + 9 - (t+2)/8` (line 183). This ensures `512(l+3) ≥ 3000(t+2)`.
2. `r = 512(l+3)` from `formBounds l`.
3. Threshold bound (`SlopeOne.threshold_le`): `formBounds l`.threshold ≤ `2^(2^e) * (1 + log[F:ℚ])^(2^s)` where `e ≥ 2(l+q) + 71` and `s ≥ l + 22`.
4. The `71` = `48+6+15+2`: `2^48` (base) + `2^6` (from `l+18 ≤ 64·2^q`) + `2^15` (from `512 = 2^9`, rounded) + `2^2` (from `(2·2^l)^2`).
5. Plugging in: `q = (t+2)/8`, `l ≈ 6t`, so `l+q = 6t+9`, and `2(l+q)+71 = 12t+18+71 = 12t+89`. **That's the exact origin.**
6. The outer `2^(2^·)`: threshold = `sizeBound^(2^35 * poly)` where `sizeBound` is polynomial in `l`.

| Layer | Value | Source |
|-------|-------|--------|
| Inner exponent | `12n + 89` | `2(l+q) + 71` where `l+q = 6n+9` → `2(6n+9)+71 = 12n+89` |
| `71` | `48+6+15+2` | `2^48` (base) + `2^6` (`l+18 ≤ 64·2^q`) + `2^15` (`512=2^9`) + `2^2` (`(2·2^l)^2`) |
| `2900` | `j` | From `mul_meanDeficit_add_lt`: `2640 + 256 < 2900` (unknowns minus conditions margin) |
| `512` | `D, r` factor | From `B = 512*A` in counting argument; makes rounding error `2A` small against `B` |

## L3 — Astra's verified sharpening: `12n+89 → ⌊23n/2⌋+84`

**Astra's changes** (from `ASTRA_FRONTIER_UNLOCK_REPORT.md` §3):
- `Range.lean`: `2^12 → 3232`, `2^13 → 6464`, `2^35 → 211815584` (= 3232 + 101·2²¹), `2^48 → 2^41`, `2^47 → 2^40`
- `Count.lean`: new `count_strict` with tighter two-centre count; `auxiliary93` (`j=93`) and `auxiliary2868` (`j=2868`, chosen)
- `Slope.lean`: `j := 2900 → 2868`, `r := 512*(l+3) → 8192*(l+3)` (16× larger chart cap); new `excess` theorem: `512*(l+3)*(h-rad) < 2874*h` (was `< 3000*h`); new `sharp_rat` choosing `l := (2874*(t+2)+511)/512 - 3`
- `Rational.lean`: `abc_explicit_sharp`: `c ≤ exp(2^2^(23*n/2 + 84)) * rad(a*b*c)^(1 + 1/(n+1))`

**Axiom receipt:** `[propext, Classical.choice, Quot.sound]` (`.check/slope.log`). All 9 modules compile in isolation on Lean 4.36.0.

**Downstream cascade (honest verdict):** the sharpening surfaces in exactly **3 statement-level constants** repo-wide:
1. `Theorems.abc`/`abc_explicit` K — `Abc.lean:23,33` (hardcoded; edit on integration)
2. `abc_numberField` error term — via `AbcNumberField.lean:88` ← `SlopeOne.lean:178`
3. **FLT threshold** `n > 2^2^89 + 6` → **`n > 2^2^84 + 6`** — `Fermat.lean:25`, `FermatEquation.lean:19-22`. **NOT automatic**: `FermatEquation.lean:22` hardcodes `rw [show 12*0+89 = 89 by norm_num]` and breaks against the sharpened theorem.

**Different branch (NOT tightened):** Serre `abcBound` uses `abc_inequality_slope_two` (`Serre/Explicit.lean:35`, `A=2^2^109` unchanged); Mordell imports `WittVanishing.Main` directly (`Mordell/VanishingChain.lean:2`); Skolem is recurrence-only (`PowerSum/Recurrence/Zeros.lean:1-3`); Erdős–Szemerédi is combinatorial (`SumProduct/Explicit.lean`); ManyTermAbc uses interpolants.

## L4 — Additive-depth / Stepanov escape hatches

**Swap 1 (kill beam i): additive Witt depth.** Replace Witt-vector charts whose depth compounds multiplicatively (`m = 2^l`) with **Buium p-jet / arithmetic-differential charts of order `l`**, where the `l`-th jet space has `l+1` coordinates and composition is *additive* in depth (`l₁+l₂`, not `2^(l₁+l₂)`). Then `Y = 2^(O(l))` and threshold becomes `2^(O(l))` — single exponential. **Kill-gate:** exhibit a chart-composition lemma where composing depths `l₁, l₂` yields depth `l₁+l₂`; if gluing inherently squares depth, the double exponential is intrinsic to the Witt architecture.

**Swap 2 (kill beam ii): exponential slope decay.** Make the imitation ratio `j/r` decay *exponentially* in `l` instead of linearly — high-order vanishing at a **single** point (Stepanov-style multiplicity, order `~2^l` with degree `~poly(l)`) instead of the two-centre count that forces `j` fixed and `r` linear. Then `l = O(log n)` suffices and `2^2^(Θ(l)) = 2^(poly(n))`. **Kill-gate:** produce explicit constants with `j_l / r_l ≤ 2^(−l)` provable from the counting argument (`mul_meanDeficit_add_lt`).

**Either swap alone leaves one exponential standing; both together** collapse `exp(2^(2^(Θ(n))))` to `exp(2^(O(n)))`.

## L5 — Bedrock

`|W_m(𝔽_p)| = p^m`. A nonzero polynomial in `m+1` Witt coordinates mod `p`, of degree `< p`, vanishing on all of `W_m(𝔽_p)`-points of a chart must have degree `≥ p^m` — this is the finitary Liouville fact the whole step-8 rests on ("integer divisible by `t^k` and smaller than `t^k` is zero", `WittVanishing/Main.lean` header). Clearing denominators across `m` Witt coordinates costs a factor `p` per coordinate, so any height threshold that certifies vanishing is `≥ p^(m·deg) = 2^(Ω(m))`. With `m = 2^l` and `l = Ω(n)`: threshold `= 2^(2^(Ω(n)))`. **The double exponential is the product of two concrete facts: (i) Witt depth compounds multiplicatively across gluing rounds (`m = 2^l`); (ii) the slope ratio `j/r` decays only linearly in `l` (`l = Ω(n)`).** Neither is a "crude constant" — both are structural to this architecture.

## Law-3 Trust Boundary Audit

| Interface | Verdict | Notes |
|---|---|---|
| `Abc` / `abc_explicit` | **PURE MATHLIB** | Only `radical`, `Nat.Coprime`, `Real.exp`, `Real.rpow` — zero custom definitions in final statement |
| `Riemann` / `GRH` | **PURE MATHLIB** | `_root_.RiemannHypothesis` is Mathlib's own definition; bridge via `dedekindXi`/`entireZeta` is standard |
| `ErdosSzemeredi` | **PURE MATHLIB** | `Finset ℤ`, pointwise `+`/`*` — zero custom definitions |
| `Skolem` | **PURE MATHLIB** | `LinearRecurrence`, `ComputablePred` — zero custom definitions |
| `Szpiro` | **HAND-ROLLED** | `tameConductor` custom (weaker than full conductor); `WeierstrassCurve ℤ` is Mathlib |
| `Mordell` | **HAND-ROLLED** | `SmoothCurve K` custom wrapper; genus may diverge from textbook |
| `Vojta` | **HAND-ROLLED (MASSIVE)** | `SmoothProperVariety`, `IsCanonical`, `IsBig`, `IsWeilFunction`, `Closeds`, `proximity`, `height` — all from `src/Definitions/Variety/` |
| `ZilberPink` | **HAND-ROLLED (EXTREME)** | `HermitianDatum`, `IsArithmetic`, `IsSubvariety`, `IsOptimal` — "comparison with Deligne/Pink not formalised" |
| `BombieriLang` | **HAND-ROLLED** | `IsGeneralType` custom; "comparison with `m K_X` not formalised" |
| `Faltings` | **HAND-ROLLED** | `AbelianVariety K` custom wrapper |
| Axioms (all) | **CLEAN** | Only `propext`, `Classical.choice`, `Quot.sound` — enforced by `Check.lean` `#guard_msgs` |
| `sorry` (all) | **NONE** | Only in `Challenge.lean` (not imported by anything) |

---

# PILLAR IV — The Erdős & Diophantine Closure Engine (2B Partition Criterion + Hidden Identity Trick)

## L0 (Statements)

**Closed unconditionally via `@Theorems.abc`:**
- **#936** (all 4 parts): `Erdos936Unconditional.lean` — `EventuallyNotPowerful` for `2^n±1`, `n!±1`
- **#977 factorial**: `FCBridge.lean:17-19` — `Tendsto (fun n ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop`

**Tier-A closable (from `FC_ABC_CLOSABLE_CATALOG.md`):**
- **Fermat–Catalan** (`Wikipedia/FermatCatalanConjecture.lean`): quality `> 1/(1/m+1/n+1/k) > 1`
- **Weak Hall** (`Wikipedia/Hall.lean`): `|y²-x³| > C·x^(1/2-ε)` — ABC on `(x³, k, y²)` gives exactly this
- **Brocard #398** (`ErdosProblems/398.lean`): `n!+1=m²` — `rad(n!) ≤ 4^n` → quality → 1, effective ABC bounds `n`

**Structurally obstructed (Tier C):**
- **#977 main** (`P(2^n-1)/n → ∞`): `rad(2^n-1)` can be `~2^n` (Mersenne-like, radical-sufficient)
- **#938** (3 powerful in general AP `d` unbounded): `a+b=2c` form, quality → 2/3 < 1
- **Hall exact** (`1/2`): ABC only gives `1/2-ε`, not exactly `1/2`
- **#364** (3 consecutive powerful): naive scan says `rad(n) ≤ √n` → quality → 1, fails — **BUT SEE META-UNLOCK BELOW**

## L1 — The 2B Partition Criterion

ABC closes a problem **iff** both hold:
1. **Direction:** the desired conclusion is a *finiteness / vanishing / tendsto-to-∞* statement — equivalently, the negation yields an infinite family of abc triples;
2. **Deficiency:** that family has `limsup log rad(abc) / log c < 1` (radical grows strictly slower than `c`).

ABC **cannot** close problems whose conclusion is *existence / infinitude / exact-set / density* along radical-**sufficient** families (`rad ~ c`), because abc's bound `c ≤ K·rad^(1+ε)` is then *consistent* with arbitrarily large `c` — the inequality points the wrong way.

**Bedrock:** `rad(n) = ∏_{p|n} p ≤ n` with equality iff `n` squarefree; deficiency `rad ≤ c^(1-δ)` is a concrete divisibility fact about prime factorizations, and abc's conclusion `c ≤ K·rad^(1+ε)` is a concrete inequality between two integers. The criterion is checkable per problem by computing `limsup log rad / log c` on the negated family.

## L2 — Why #936 and #977-factorial close

**#936 (powerful numbers):** `n` powerful ⇒ `rad(n) ≤ √n`. For `2^n ± 1` or `n! ± 1` powerful, the triple `(1, 2^n−1, 2^n)` (resp. `(1, n!, n!+1)`) has `rad(abc) ≤ rad(2^n−1)·2 ≤ c^(1/2+o(1))`. Deficiency `δ = 1/2`. ABC at `ε = 1/4` closes it. Quantifier direction: **finiteness** ("eventually not powerful").

**#977 factorial:** if `P(n!+1) ≤ C·n` infinitely often, then `rad(n!·(n!+1)) ≤ rad(n!)·P(n!+1)^{ω(n!+1)}` grows like `n!·poly(n)` while `c = n!+1`. Small max-prime-factor ⇒ radical deficiency ⇒ finiteness of counterexamples ⇒ `Tendsto ... atTop atTop`. Quantifier direction: **finiteness** (the tendsto statement is equivalent to "for all C, only finitely many n with P(n!+1) ≤ Cn").

## L3 — META-UNLOCK: The Polynomial-Identity Lift Operator (#364)

**The discovery:** Naive `a + b = c` scanning **MISSED #364** (3 consecutive powerful numbers). The FC catalog listed it as Tier C obstructed: "powerful numbers have `rad(n) ≤ √n`, quality → 1, criterion (b) fails."

**The hidden identity:** `(n-1)(n+1) + 1 = n²`

If `n-1, n, n+1` are all powerful, then:
- `a = (n-1)(n+1) = n²-1` is powerful (product of two powerful numbers; `gcd(n-1,n+1) ∈ {1,2}`)
- `b = 1`
- `c = n²` is powerful (square of powerful)

**Radical computation:**
- `rad(a) = rad((n-1)(n+1)) ≤ rad(n-1)·rad(n+1) ≤ √(n-1)·√(n+1) ~ n`
- `rad(c) = rad(n²) = rad(n) ≤ √n`
- `rad(abc) = rad(a·1·c) = rad(a)·rad(c) ≤ n·√n = n^(3/2)`
- `c = n²`, so `log rad / log c ≤ (3/2)·log n / (2·log n) = 3/4`
- **Quality = `log c / log rad ≥ 4/3 > 1`**

ABC with `ε = 1/4` gives `n² ≤ K·(n^(3/2))^(5/4) = K·n^(15/8)`, so `n^(1/8) ≤ K` — bounding `n` effectively. **#364 is CLOSED by ABC via the polynomial identity.**

**The Polynomial-Identity Lift Operator (formalized):**
> Given a Diophantine problem asking about the non-existence of `k` consecutive/algebraically-related integers with property `P` (e.g., powerful), search for low-degree polynomial syzygies `P(x₁,...,x_k) + Q(x₁,...,x_k) = R(x₁,...,x_k)` where `P, Q, R` are products of the `k` terms (or simple polynomials therein) such that the abc triple `(P, Q, R)` has `limsup log rad(PQR) / log R < 1`. The identity `(n-1)(n+1) + 1 = n²` is the degree-2 instance for `k=3` consecutive integers.

**Generalization:** For `k` consecutive powerful numbers `n, n+1, ..., n+k-1`, search for identities of the form `∏_{i∈S} (n+i) + ∏_{j∈T} (n+j) = ∏_{l∈U} (n+l)` with `S ⊔ T ⊔ U = {0,...,k-1}` that concentrate `rad` below `c`. The `(n-1)(n+1)+1=n²` identity is the `k=3` case with `S={0,2}, T={}`, `U={1}` (shifted).

## L4 — Why #977-main, #938, and exact Hall are obstructed

| Problem | Naive family | `limsup log rad / log c` | Verdict |
|---|---|---|---|
| #977 main (`P(2^n-1)/n → ∞`) | `(1, 2^n-1, 2^n)` | Can be `~1` (Mersenne: `2^n-1` prime ⇒ `rad = 2^n-1 ~ c`) | **Obstructed** — radical-sufficient |
| #938 (3 powerful in AP `d`) | `(a, d, a+d)` with all powerful | `rad ≤ √a·√d·√(a+d)`, quality → 2/3 < 1 | **Obstructed** — quality < 1 |
| Hall exact (`\|y²-x³\| > C·x^(1/2)`) | `(x³, k, y²)` | ABC gives `k > C·x^(1/2-ε)`, not `1/2` exactly | **Obstructed** — ε-loss is structural |
| #364 (3 consecutive powerful) | Naive: `(n, 1, n+1)` — quality → 1 | **Via identity:** `(n²-1, 1, n²)` — quality `4/3 > 1` | **CLOSED** via Polynomial-Identity Lift |

## L5 — Bedrock

`rad(n) = ∏_{p|n} p ≤ n` with equality iff `n` squarefree. For powerful `n` (every prime exponent ≥ 2), `rad(n) ≤ √n`. The polynomial identity `(n-1)(n+1) + 1 = n²` is a concrete algebraic fact — `n² - 1 + 1 = n²` — that rearranges the prime factorizations of three consecutive integers into an abc triple where the radical is `≤ n^(3/2)` while `c = n²`. The quality `4/3` is `log(n²) / log(n^(3/2)) = 2/(3/2) = 4/3`. No metaphysics — just prime factorizations and a polynomial identity.

---

# PILLAR V — Cross-Pillar Braiding (SOP-22b) & Concrete Next-Wave Kill-Gates (U-1..U-5)

## Law-5 Braiding Matrix (zero vocabulary smuggling; every link names an exact typed operator + falsifiable Stage-1 kill-gate)

| # | From → To | Exact typed operator | Stage-1 kill-gate |
|---|---|---|---|
| B-1 | `Seed` → `math0/StrassenPositivstellensatz` | `catalytic_square_obstruction` restated in math0-native language (asymptotic restriction `≼`, catalytic cone, monotone functionals); Seed contributes only existence proof of separator | Produce math0-native theorem: "if monotone `F` has `F(diagonal) > max(F(horizontal), F(vertical))` and `F` positive on catalyst, then `¬(n•diagonal + c ≼ {n•horizontal + c, n•vertical + c})` catalytically" |
| B-2 | `math0/PQ07TightMoves` → `Seed/SeedCatalytic` | `finite_power_tight_moves` (equality moves with independent multiplicities) ↔ `tight_catalytic_iff` (tight constraints in duality) — same object: boundary points of catalytic cone where supporting functional forced to equality | Prove the two theorems are inter-derivable given Strassen duality (`rel_of_forall_lt`) |
| B-3 | `Seed` → `CastelnuovoSeveri` | `hasNonTreeFunctional` → Step 2 magnifies to `ν(t,1) = 1+t²+o(t²)` → Gaussian model → adelic height → digit orthogonality at `𝔭` | If Step 2 cannot produce `t²` curvature from a non-tree metric, the entire RH chain collapses — falsifiable by attempting the magnification with a tree metric (must fail) |
| B-4 | `WittVanishing` → `Abc`/`Szpiro`/`Fermat` | `Atlas.exists_vanishingChain` → `exists_isAuxiliary_two_pow` → `abc_inequality_slope_one` → `le_exp_mul_radical_rpow` → `Theorems.abc` | If the additive-depth swap (Buium p-jets, depth `l₁+l₂`) is provable, `exp(2^(2^(Θ(n))))` collapses to `exp(2^(O(n)))` across all 7 pillars routing through Witt vanishing |
| B-5 | `CastelnuovoSeveri` → `Cogentic` (Cohen-Lenstra) | Digit orthogonality at split primes → height bounds on unramified extensions → class group distribution | If `Corollaries/FieldCount` height bounds + digit orthogonality at split primes yield the Cohen-Lenstra measure for 5-torsion (avg = 2), the bridge is confirmed; otherwise obstructed |
| B-6 | `WittVanishing` → `math0/WeierstrassPadic` | p-adic valuation filtration on Witt coordinates forcing divisibility `v_p(c_n) ≥ Σ ⌊n/p^(2k+1)⌋` — same bare operator as math0's all-primes p² cusp-form congruence | Exact mod-p² replay on ≥3 primes with composite-modulus matched null (k=21 failure) reproduced |
| B-7 | `Seed/Shellsort` → `Moissanite-Labs` | Pratt's Shellsort as sorting network (`O(t²)` passes for `2^t` elements) — exact same object | Already verified: `Lib/Circuit/Shellsort.lean` formalizes Pratt 1972 |
| B-8 | `Abc` → `Erdős closure engine` | 2B partition criterion: compute `limsup log rad(abc)/log c` on negated family; Polynomial-Identity Lift for hidden syzygies | Apply to all 556 open formal-conjectures entries; produce certified closable-vs-obstructed ledger |

## U-1..U-5 Concrete Next-Wave Kill-Gates

### U-1: Additive-depth chart-composition kill-gate (HIGHEST EV)
- **Target:** `repo/src/New/WittVanishing/Gluing/`
- **Question:** Can composing two charts of Witt depths `l₁, l₂` yield a chart of depth `l₁ + l₂` (additive) instead of `2^(l₁+l₂)` (multiplicative)?
- **Kill-gate:** If additive composition is provable → double exponential collapses to single across abc, AbcNumberField, Szpiro, Serre slope-two, Mordell, Subspace, ManyTermAbc. If refuted (gluing inherently squares depth) → double exponential is intrinsic to Witt architecture; EV shifts to Swap 2 (exponential slope decay via Stepanov-style single-point vanishing).
- **Falsifiable:** Produce a Lean lemma in `Gluing/` with additive depth composition, or prove impossibility.

### U-2: Exponential slope decay kill-gate (Swap 2)
- **Target:** `repo/src/New/Vojta/Abc/AuxiliaryPolynomial.lean` (`mul_meanDeficit_add_lt`)
- **Question:** Can the imitation ratio `j/r` decay exponentially in `l` (i.e., `j_l/r_l ≤ 2^(-l)`) via single-point high-order Stepanov-style vanishing?
- **Kill-gate:** If `j_l/r_l ≤ 2^(-l)` is provable from the counting argument → `l = O(log n)` suffices → `2^2^(Θ(l)) = 2^(poly(n))`. If not → the two-centre count structurally forces linear decay.
- **Falsifiable:** Produce explicit constants `j_l, r_l` with `j_l/r_l ≤ 2^(-l)` and a proof from `mul_meanDeficit_add_lt`.

### U-3: Polynomial-Identity Lift systematic search
- **Target:** All 556 open `formal-conjectures` Erdős entries
- **Question:** For each problem about `k` consecutive/algebraically-related integers with property `P`, does there exist a low-degree polynomial syzygy `P(x) + Q(x) = R(x)` concentrating `rad` below `c`?
- **Kill-gate:** Automated search over degree-≤4 syzygies for each problem; certified ledger of closable-via-identity vs. obstructed.
- **Falsifiable:** Produce the search script + results table; any problem marked "closable" must have an explicit identity + quality computation.

### U-4: Integrate Astra's sharpened chain into `repo/`
- **Target:** Replace `New/WittVanishing/Range.lean`, `New/Vojta/Abc/{AuxiliaryPolynomial,SlopeOne,Rational}.lean` with `Astra/` versions
- **Required edits:** `Abc.lean:23,33` (hardcoded `12*n+89`); `FermatEquation.lean:22` (hardcoded `rw [show 12*0+89 = 89]`); `Rational.lean:20-21` (helper hardcodes `2^2^(12*n+89)`)
- **Kill-gate:** Full `lake build` passes with `abc_explicit` constant `exp(2^2^(⌊23n/2⌋+84))` and FLT threshold `2^2^84+6`.
- **Falsifiable:** `lake build Check` succeeds; `#print axioms` shows only 3 standard axioms.

### U-5: Fix `FCBridge.lean` compile error
- **Target:** `astra_unlocks/FCBridge.lean:8`
- **Error:** `.prod id : ℝ` — type mismatch (`id : ℕ → ℕ` vs expected `ℕ → ℝ`)
- **Fix:** Replace `.prod id : ℝ` with `.prod fun p => (p : ℝ)`
- **Kill-gate:** File compiles on Lean 4.36.0 with axiom receipt `[propext, Classical.choice, Quot.sound]`.
- **Falsifiable:** `lean FCBridge.lean` succeeds.

---

# CONCLUSION

The `lsernau/abc-lean` engine is a **genuine, kernel-checked proof** of abc, RH, GRH, and 280+ other statements using a novel 16-step architecture: planar tensor network diagonalization (Seed) → non-tree metric → normed plane with `t²` curvature → Gaussian model → adelic model → p-adic digit filtrations → lift to characteristic 0 → Castelnuovo-Severi (RH) or Witt vanishing (abc) → Vojta inequality machinery.

**Five pillars, five bedrocks:**
1. **Seed:** The four-point condition for tree metrics is a concrete combinatorial fact; its violation is proved by Cantor diagonalization on planar tensor networks with Shellsort multiset verification.
2. **CastelnuovoSeveri:** Digit orthogonality mod `𝔭` (finite combinatorial fact about base-`p` expansions) + height as intersection number (product formula on filtration cone) replace Stepanov differentiation.
3. **WittVanishing:** Double exponential = product of two structural facts: (i) Witt depth `m = 2^l` compounds multiplicatively; (ii) slope ratio `j/r` decays only linearly, forcing `l = Ω(n)`.
4. **Erdős closure:** 2B partition criterion (`limsup log rad/log c < 1` on negated family) + Polynomial-Identity Lift (`(n-1)(n+1)+1=n²` giving quality `4/3 > 1` for #364).
5. **Cross-pillar braiding:** 8 exact-operator bridges identified, each with a falsifiable Stage-1 kill-gate; zero vocabulary smuggling (Law 5).

**Top 5 actionable unlocks:**
1. **U-1:** Additive-depth chart-composition kill-gate — collapses all double exponentials repo-wide if provable.
2. **U-4:** Integrate Astra's `12n+89 → ⌊23n/2⌋+84` sharpening (3 manual edits required).
3. **U-3:** Systematic Polynomial-Identity Lift search across 556 open Erdős problems.
4. **U-2:** Exponential slope decay via Stepanov-style single-point vanishing.
5. **U-5:** Fix `FCBridge.lean:8` compile error (one-line fix).

**Law-3 trust boundary:** `Abc`/`Riemann`/`GRH`/`ErdosSzemeredi`/`Skolem` are pure Mathlib (zero vacuity). `Szpiro`/`Mordell`/`Vojta`/`ZilberPink`/`BombieriLang`/`Faltings` rest on hand-rolled definitions needing Mathlib bridges (README admits: "agreement with textbook definitions is not proved").
