# VERDICT: MIXED_PARTIAL_FAITHFULNESS_DETAILED

**Object:** `constantterm/gln` `Challenge.lean` (37,779 lines), 2026-12-29. **Method:** reading, a static Python audit, and read-only `gh api`. No Lean was run.

## 1. Answer

**The classical headline statements say what their names suggest, as far as I traced them. I found no vacuity, circularity or degenerate-conclusion defect in anything I read.**

The verdict is MIXED, not FAITHFUL, for two reasons. Neither is an error I found in a statement.

1. **Some headline theorems are not textbook statements.** `cusp_forms_are_covers`, `points_are_zeros_definition`, `shtukas_definition` and parts of `section_conjecture_theorem` and `cusp_forms_equiv_irreducible_representations` are new theorems in the author's own language (`World`, `Theta`, `Cover`, `Extension`, `Langlands`). They cannot be "faithful to the literature", because the literature has no counterpart.
2. **I did not trace every clause.** Section 2 says which.

**On the Riemann Hypothesis:** the last conjunct of `Results.riemann_hypothesis_standard_and_pairs` is literally Mathlib's own `RiemannHypothesis`. No custom definition stands between that conjunct and `riemannZeta`. So a sound, completed check of this theorem would mean the classical RH is proved in Lean.

**What this does not establish:** that the theorems are true. That rests on kernel receipts published at MIT, which I read but did not reproduce. `comparator` and Lean paranoid were still listed as running (page stamp 06:34 UTC, re-read 12:41 UTC).

## 2. Status of all 29 headline theorems

"Read" means the headline clauses and their main definitions, not every one of the hundreds of helper declarations. "Partial" lists what was read.

| Theorem (line) | Traced | Finding |
|---|---|---|
| `riemann_hypothesis_standard_and_pairs` (37634) | Read | Standard GRH for GL_n and pairs, plus Mathlib's RH |
| `riemann_hypothesis_automorphic_and_sato_tate` (37664) | Read | Standard conjectures (GRH for lifts, Sato–Tate) |
| `grandRiemann` (37736) | Read | Conjunction of the two above |
| `ramanujan_selberg` (37630), `ramanujan` (37730) | Read | Standard |
| `eigenvalue_one_quarter_implies_artin` (37647) | Read | Standard |
| `artin_type_implies_artin` (37684) | Read | Standard |
| `eigenvalueOneQuarter` (37738) | Read | Conjunction of the two above |
| `galois_to_automorphic` (37661) | Read | Standard |
| `automorphic_to_galois` (37672) | Read | Standard |
| `p_curvature_theorem` (37725) | Read | Standard |
| `arthurForm` (37770), `genericTempered` (37775) | Read | Standard, for split reductive groups |
| `section_conjecture_theorem` (37699) | Partial: proper, open and birational forms read; anabelian reciprocity, Tower and ProP clauses not | Read part standard; the rest is author's language |
| `hasse_weil_smooth_proper` (37692) | Partial: Hasse–Weil–Serre, projector, good reduction, finite type; internals of `Chow`, `ProperChow`, `Mixed` not | Read part standard |
| `weight_monodromy_theorem` (37681) | Partial: 3 of 4 clauses | Read part standard |
| `arithmetic_representations_de_rham` (37677) | Partial: 2 of 4 clauses | Read part standard |
| `purity_and_riemann_hypothesis` (37643) | Partial: `HasseWeilWithTrueFactors`, `PureRepresentations` | Read part standard |
| `base_change_induction_strong_artin` (37639) | Partial: `Model.StrongArtin`, `Model.Transfers` | Read part standard |
| `weights_zero_one_iff_abelian_varieties` (37686) | Partial: `FontaineMazurWeightsZeroOne` only | Read part standard |
| `riemannForMotives` (37732), `automorphyOfMotives` (37734) | As their parts | Conjunctions of theorems above |
| `words` (37621) | Partial: `LLC`, `Words`, and the role of the other clauses | Well-posedness dictionary (section 7) |
| `cusp_forms_are_covers` (37627) | Read at statement level | **Novel, author's language** |
| `points_are_zeros_definition` (37753) | Read at statement level | **Novel, author's language** |
| `shtukas_definition` (37755) | Outer statement only | **Novel, author's language** |
| `cusp_forms_equiv_irreducible_representations` (37650) | Partial: `Langlands`, `Bijection` | **Partly novel** |
| `functoriality_all_representations` (37658) | **Not traced** beyond clause names | No finding |
| `periodRings` (37757) | **Not traced** | No finding |

## 3. Ground truth and structural audit

- **Hashes:** both raw files match the brief (`7192667d…4e1d`, `ed38cb3f…b18e`). Their git blob hashes equal those in the live repo, so nothing has changed since.
- **Script:** `gln_audit/audit_gln_challenge.py` passes R4 3/3. The three outputs are byte-identical, and there are zero `assert` statements.
- **Contents:** 3,367 `def`, 377 `abbrev`, 689 `structure`, 44 `class`, 6 `inductive`, 438 `theorem`, 10 `lemma`, 299 `instance`, 643 `new_file`.
- **Escape hatches:** zero `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `csimp`, `native_decide`, `run_cmd`, `initialize`, `sorryAx`. One `elab` (line 14) and one tactic `macro` (line 10473).
- **`sorry`:** 516, in 419 theorems, 10 lemmas and 87 instances. Every owner is an exact `comparator.json` target. **None is in a `def` or `structure` body.**
- **Targets:** 3,858 = 29 `Results.*` + 3,829 auxiliary, of which 3,337 are `_proof_N`. Three named targets looked missing from my index; they come from the `deriving` clause at line 30224.
- **Choice:** `Classical.epsilon` 55 times, `Classical.choice` 2, dotted `.choose` 64 and `.choose_spec` 19. These are the places where a junk value could hide. The `words` clauses exist largely to rule that out.
- **Shadowing:** no root-level declaration in the file, and no full name in my index that collides with a Mathlib name.

### 3.1 `new_file`

```lean
14  elab "new_file" m:(ppSpace ident)? : command => do
15    if let some m := m then modifyEnv (·.setMainModule m.getId)
16    modifyEnv (auxLemmasExt.setState · {})
17    modifyEnv (Match.matcherExt.setState · {})
18    modifyEnv (sparseCasesOnCacheExt.setState · {})
19  end
```

It optionally renames the main module (2 of 643 uses) and clears three elaborator caches: auxiliary lemmas, matchers and sparse `casesOn`. The effect is on **which names Lean generates** (`_proof_N`, `match_N`), so that one file reproduces the names of a multi-file library. It adds no declaration, axiom or option. Both `con-leche --compare` and `comparator` work on exported kernel terms and recheck them, so elaborator caches are out of the trust path. **I see no soundness gap.** This is from reading, not from a test.

### 3.2 Mathlib footprint of `grandRiemann`

This is textual name resolution against Mathlib at the pinned commit `d13f23b7`. It over-approximates and can miss instances and notation.

| Constant | Reached? |
|---|---|
| `RiemannHypothesis` | **Yes**, literally, at line 37637 |
| `riemannZeta` | Not named; reached by unfolding Mathlib's `RiemannHypothesis` |
| `DirichletCharacter`, `LSeries`, `UpperHalfPlane`, `Complex.log` | **No** |
| `Complex.Gammaℝ`, `Complex.Gammaℂ`, `HasProd`, `Differentiable` | Yes |
| `NumberField`, `AdeleRing`, `FiniteAdeleRing`, `InfiniteAdeleRing`, `HeightOneSpectrum` | Yes |
| `MeasureTheory` (Haar measure, integrals) | Yes |
| `Scheme`, `Spec` | Yes, but only through Sato–Tate clauses about varieties (lines 24297, 25471, 33256) |

Consequence: the GRH clauses speak about the file's own Euler products, not Mathlib's `LSeries`. For ζ the bridge is literal. **For Dirichlet L-functions the bridge is mathematics I checked by eye, not a stated clause.** The appendix lists the leaves for nine theorems.

## 4. `grandRiemann`

```lean
37634  theorem riemann_hypothesis_standard_and_pairs : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Model.GrandRiemann ε rec F ∧
37635        SectionsAndComplements.Close.NonUnitaryPairs.GrandRiemann ε rec F ∧ SectionsAndComplements.Close.NonUnitaryPairs.Exist rec F ∧ SectionsAndComplements.Close.NonUnitaryPairs.AutomorphicFormDictionary ε rec F) ∧
37636      (MainClauses.ArithmeticGeometry.GrandRiemannIsobaric ∧ MainClauses.ArithmeticGeometry.GrandRiemannCuspidal ∧ MainClauses.ArithmeticGeometry.GrandRiemannPairs) ∧
37637      ((MainClauses.ArithmeticGeometry.Growth.Exponents ∧ MainClauses.ArithmeticGeometry.Growth.AllSums ∧ MainClauses.ArithmeticGeometry.Growth.AllPairs) ∧ MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders ∧ SectionsAndComplements.Close.Gu.Products) ∧ MainClauses.ArithmeticGeometry.RankinSelbergFactors ∧ _root_.RiemannHypothesis := sorry
```

Mathlib at the pinned commit (`NumberTheory/LSeries/RiemannZeta.lean`):

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

**Does it literally imply classical RH? Yes.** It is a conjunct with no hypotheses. The `_root_.` prefix rules out the file's one homonym (line 23778).

**How L-functions are defined.** As completed Euler products of local factors taken from genuine local parameters:

```lean
22044  def polar (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod
22045  
22046  def IsEntireCompletedLFunction (x : ℝ) (T : Multiset ℝ) (Ξ : ℂ → ℂ) : Prop := Differentiable ℂ Ξ ∧ OrderLeOne Ξ ∧
22047    ∀ s : ℂ, 1 - x < s.re → inverseArchimedeanLFactor A s ≠ 0 ∧ HasProd (fun v => (localLFactorInv A v s)⁻¹) (Ξ s * inverseArchimedeanLFactor A s / polar T (s + x))
22048  
```

**The conclusion.** Entire continuation, functional equation, conductor and zeros are all proved outputs, not fields of a hypothesis:

```lean
22055  structure Riemann (x : ℝ) (T : Multiset ℝ) : Prop where
22056    equation : ∃ Ξ Ξ', IsEntireCompletedLFunction A x T Ξ ∧ IsEntireCompletedLFunction (dualI A) (-x) (T.map Neg.neg) Ξ' ∧ (∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ ∀ s, Ξ s = 0 → s.re = 1 / 2 - x
22057    unramified : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1
22058    conductor : ∃ (C : ℝ) (η : ℂ), IsConductor A C ∧ ‖η‖ = 1 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - (s + x))
22059    dual : (∀ v, finiteParameter (ptV k v) (dualI A) = dualP (finiteParameter (ptV k v) A)) ∧ (∀ w, realParameter (dualI A) w = dualP (l := locR) (realParameter A w)) ∧
22060      ∀ w, complexParameter (dualI A) w = (complexParameter A w).map fun a => (-a.1, -a.2)
22061  
22062  end
22063  
22064  def GrandRiemannIsobaric : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A →
22065    Riemann A 0 (poles A) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧ poles (dualI A) = (poles A).map Neg.neg ∧ ∀ x : ℝ, Riemann (A.map (normTwist x)) x (poles A)
22066  
22067  def GrandRiemannCuspidal : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), ∃ (x : ℝ) (π₀ : CF k), π₀.f.Unitary ∧ π = normTwist x π₀ ∧ Riemann {π} x (poles {π₀})
```

`T` is the multiset of pole positions. `Ξ` has the polar factor cleared, so the zero clause covers every zero of the completed function. The twist `x` moves the critical line to `1/2 − x`, which is correct for a non-unitary normalisation.

The second formulation, over the cuspidal `Rep` model, ends the same way:

```lean
23628  variable {F} in
23629  def Riemann {n : ℕ} (ψ : Fam F n) (T : Multiset ℝ) : Prop := Nice ε ψ T ∧ Root ε ψ ∧ ∀ (X : Aux F) (E : ℂ → ℂ), Differentiable ℂ E →
23630    (∀ s : ℂ, 1 < s.re → ∃ x, HasCompletedEulerProduct X ψ s x ∧ E s = CompletedLFunctionResults.pol (CompletedLFunctionResults.edge T) s * x) → OrderLeOne E ∧ ∀ s, E s = 0 → s.re = 1 / 2
23631  
23632  def Ramanujan : Prop := ∀ n (π : Rep F n), π.Cuspidal → π.Unitary → π.Tempered ∧ (∀ φ, π.Rec rec φ → φ.Tempered) ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
23633  
23634  def MultiplicityOne : Prop := ∀ n (φ ψ : Fam F n), Isobaric rec φ .univ → Isobaric rec ψ .univ → (∀ᶠ v in cofinite, (φ.fin v).Iso (ψ.fin v)) → φ.Iso ψ
23635  
23636  def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n), 0 < r → ψ.IsIsobaricSum rec π 0 →
23637    (∃ T, Riemann ε ψ T ∧ ∀ t, T.count t = {i | CompletedLFunctionResults.IsAbs (π i) t}.ncard) ∧
23638    ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, 0 < r' → ψ'.IsIsobaricSum rec π' 0 → ψ.IsTensorFamily ψ' χ →
23639      Isobaric rec χ {0} ∧ ∃ T, Riemann ε χ T ∧ ∀ t, T.count t = {p : Fin r × Fin r' | CompletedLFunctionResults.Contra (π p.1) (π' p.2) t}.ncard
```

- **Hypothesis `IsLocalLanglandsData a ε rec`:** discharged by `LLC` (8289), which asserts existence and uniqueness of `a, ε, rec`. It is not vacuous unless `words` is false.
- **`0 < r`:** excludes the empty sum, where the statement would be degenerate.

## 5. `ramanujan` and `eigenvalueOneQuarter`

```lean
23632  def Ramanujan : Prop := ∀ n (π : Rep F n), π.Cuspidal → π.Unitary → π.Tempered ∧ (∀ φ, π.Rec rec φ → φ.Tempered) ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
```

- **Conclusion only.** Temperedness and `‖z‖ = 1` appear on the right of the arrow. `Cuspidal`, `Unitary` and `HasSatakeParameters` do not mention size.

```lean
8648  def Cuspidal : Prop := 0 < n ∧ π.W = ⊥ ∧ ∀ φ ∈ π.V, HasVanishingConstantTerms φ
8649  
8650  def Unitary : Prop := ∀ z : (Ad F)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ φ ∈ π.V, rt (blockScalarDiagonal n z) φ - c • φ ∈ π.W
```

```lean
8661  def HasSatakeParameters (v : Pl F) (a : Multiset ℂ) : Prop := a.card = n ∧ ∃ φ ∈ π.V, φ ∉ π.W ∧ (∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
8662    ∀ ϖ, Unif v ϖ → ∀ i ≤ n, hecke v (blockScalarDiagonal i ϖ) φ - ((√(q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • φ ∈ π.W
```

The Satake condition is the standard one: spherical vector, Hecke operator `i`, eigenvalue `q^{i(n−i)/2} e_i(a)`.

**Selberg:**

```lean
4270  def SelbergConj : Prop := ∀ (τ : k →+* ℂ) (f : Form k) (l : Multiset ℂ), HasInfinitesimalCharacter τ f.φ l → SphericalAt τ f → ∀ z ∈ l, z.re = 0
4271  
4272  end
4273  
4274  def Laplace : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ l, ClassicalForms.MaassFn N l φ → ∀ z ∈ l, z.re = 0) ∧
4275    ∀ c, ClassicalForms.LapFn N c φ → ∃ x : ℝ, c = x ∧ ((n : ℝ) ^ 3 - n) / 24 ≤ x
```

At n = 2 the bound (n³ − n)/24 is 1/4, as it should be.

**Maass forms of eigenvalue 1/4.** This is the classical definition on Mathlib's upper half-plane, Laplacian and Γ₀(N):

```lean
24885  structure IsMaassForm (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
24886    smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
24887    automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z
24888    bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C
24889    cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0
24890    eigenvalue : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4
24891  
24892  noncomputable def maassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
24893    (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
24894      ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))
24895  
24896  def EigenvaluesAreAlgebraic : Prop :=
24897    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < N → IsMaassForm N χ f →
24898      f ≠ 0 → (∀ n, 0 < n → maassHecke χ n f = a n • f) → ∀ n, 0 < n → IsAlgebraic ℚ (a n)
```

- `f ≠ 0` is assumed explicitly, so the zero form does not make it degenerate.
- The adelic version asserts that such forms exist (`nonempty`, 25014).
- The Artin direction (18033, 24977, 22691–22724) matches forms to continuous representations into GL₂(ℂ) with Frobenius–Satake matching.

## 6. Reciprocity, varieties, section conjecture, p-curvature

### 6.1 Langlands reciprocity for GL_n

```lean
23677  structure Geometric : Prop where
23678    continuous : Continuous ρ
23679    ramified : {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
23680      ∃ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g ≠ 1}.Finite
23681    deRham : FontaineMazurTheory.IsDeRham ρ
23682  
23683  def Eigenvalues [NumberField F] (𝔭 : Ideal (𝓞 F)) (b : Multiset ℂ) : Prop :=
23684    ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭 → ∀ g : Gal(AlgebraicClosure F/F),
23685      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭 ∈ 𝔓) → ((ρ g⁻¹).val.charpoly.map ι.toRingHom).roots = b
```

```lean
23721  structure AdicReciprocity : Prop where
23722    galois (ψ : Fam F r) : Isobaric rec ψ .univ → Algebraic ψ → ∃ ρ, Geometric ρ ∧ IsSemisimple ρ ∧ Matching ι ρ ψ
23723    automorphic (ρ) : Geometric ρ → IsSemisimple ρ → ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Matching ι ρ ψ
23724    form_unique (ρ) (ψ ψ' : Fam F r) : Isobaric rec ψ .univ → Isobaric rec ψ' .univ → Matching ι ρ ψ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')
23725    representation_unique (ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ) : Isobaric rec ψ .univ → Continuous ρ → IsSemisimple ρ → Continuous ρ' → IsSemisimple ρ' →
23726      Matching ι ρ ψ → (Matching ι ρ' ψ ↔ ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹)
23727    cuspidal (ρ) (ψ : Fam F r) : Geometric ρ → IsSemisimple ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → Algebraic ψ ∧ (IsIrreducible ρ ↔ ∃ π : Rep F r, π.Cuspidal ∧ π.Rec rec ψ)
```

- "Geometric" means continuous, ramified at finitely many primes, and de Rham above ℓ. Purity and automorphy are not assumed.
- Matching is at almost all places through **geometric** Frobenius (`ρ g⁻¹`), used consistently with the local Artin map at 8124.
- `Isobaric … .univ` allows arbitrary real exponents. That is needed for non-pure sums.
- Compatibility at every place, not only almost all, is asserted separately (32017–32025, 10101–10107, 8489–8494).

### 6.2 Hasse–Weil

```lean
24287  def GeometricRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Geometric ρ →
24288    (∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ ∀ ψ', Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')) ∧ (IsIrreducible ρ → ∃ w, IsPure ι ρ w)
24289  
24290  def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
24291    ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i
```

- Varieties are smooth of relative dimension d with a closed immersion into projective space (9620).
- Cohomology is ℓ-adic étale cohomology (9685).
- The functional equation `Λ s = ±Λ (i+1−s)`, integral Euler factors and Hodge numbers are conclusions (24268).

### 6.3 A clause I tried to break

`HasseWeilWithTrueFactors` (7688) gives true inertia-invariant Euler factors but **does not assume ρ semisimple**. That looked false: a non-split extension can lose inertia invariants. It survives. For pure pieces of equal weight, Hom(σ₂, σ₁(1)) vanishes at 𝔭 ∤ ℓ on weight grounds, so local extension classes are unramified and invariants stay exact. Primes above ℓ are handled separately by the `β` factors. This needs weight-monodromy, which the file also asserts.

### 6.4 Section conjecture

```lean
29491  end fundamentalGroup
29492  
29493  structure Conclusion (X : Over (Spec (.of K))) : Prop where
29494    basePoint : Nonempty (GeomPoint X)
29495    projection (ξ : GeomPoint X) : ∃ pr : EtaleFundamentalGroup ξ →ₜ* Gal K, Function.Surjective pr ∧ ∀ γ σ, pr γ = σ ↔ Above γ σ
29496    equivalence (ξ : GeomPoint X) : Equivalence (Section.IsGeometricallyConjugate (ξ := ξ))
29497    bijection (ξ : GeomPoint X) : ∃ e : RatPoint X ≃ Quot (Section.IsGeometricallyConjugate (ξ := ξ)), ∀ x s, e x = Quot.mk _ s ↔ s.IsSectionOfPoint x
29498  
29499  def SectionConjecture : Prop :=
29500    ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
29501      [GeometricallyConnected X.hom], 2 ≤ genus X → Conclusion X
```

- π₁ is the automorphism group of a fibre functor on finite étale covers. Sections are continuous and lie over Gal(K).
- `bijection` is Grothendieck's statement, up to geometric conjugacy.
- A separate conjunct asserts that a genus ≥ 2 curve exists over every number field.
- The open form (35081) correctly separates cuspidal sections, and the birational form (35102) correctly has no genus condition.

### 6.5 p-curvature

```lean
35887  def GrothendieckConjecture : Prop :=
35888    ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
35889      [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
35890      [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (C : BundleConnection k E),
35891      C.ZeroPCurvatures ↔
35892        ∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsFinite π ∧ Etale π ∧ Surjective π ∧ C.IsTrivialOn π
```

This is the Grothendieck–Katz conjecture for bundles on smooth integral schemes in characteristic 0. `KatzConjecture` (35962) is the Lie-algebra form.

## 7. The unusual headline items

- **`words`** is the anti-vacuity dictionary. It asserts that the chosen objects exist, are unique, and match standard ones: local Langlands (8289), `rec'` (22785), completed L-data, Deligne constants, period rings. It is a headline because `rec'` is defined by `Classical.epsilon` (1597) and would be junk without it.
- **`cusp_forms_are_covers`** says every cuspidal eigenform on GL_n comes from an irreducible unitary representation of a symmetry group of the author's model:

```lean
15347  def IsCover (f : Eigenform n E) : Prop :=
15348    ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N →
15349      Nonempty (Labels N E) ∧ ∀ Λ : Labels N E, ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ,
15350        (∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = params f v) ∧
15351        ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤
15352  
```

  This contains Ramanujan, since unitary matrices have eigenvalues of absolute value 1. The quantifier over models could have been vacuous, but `OneGroup` (23273) asserts a model exists.
- **`points_are_zeros_definition`** realises zeros of ζ as eigenvalues on a Hilbert space of "rational points" of y² = x³ − x. The link is to Mathlib's `completedRiemannZeta`. It carries its own guard:

```lean
19039  def IsExample (L : Lin) [World L] : Prop := ∃ (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (k : Type) (_ : Field k) (_ : Ground k)
19040    (_ : CharZero k) (_ : Module k L.M) (_ : Scalars k L) (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Z.Lie ∧ N.field = Θ.field
19041  
19042  def HardExampleExists : Prop := ∃ (L : Lin) (_ : World L), IsExample L ∧ Hard L
```

- **`shtukas_definition`** is an existence statement for the author's constructed objects (37222). Not a classical conjecture.
- **`arthurForm`** is Arthur's unramified form of Ramanujan for split reductive groups: each spectral parameter is an sl₂ part times a unitary part (37477). It guards that groups, dual Lie algebras and spectrum exist.
- **`genericTempered`** says generic Iwahori-fixed unitary representations in the spectrum are tempered (37570).

## 8. Trap matrix

A = vacuous hypotheses, B = conclusion baked into a definition, C = degenerate conclusion.

| Target | A | B | C |
|---|---|---|---|
| `grandRiemann` | Clear. RH conjunct has no hypotheses | Clear. Zeros, continuation, functional equation are outputs | Clear. `0 < r`; covers every zero |
| `ramanujan` | Clear. 31430 asserts cuspidal unitary π for every n > 0 | Clear | Clear. Every place, every Satake parameter |
| `eigenvalueOneQuarter` | Clear. 25014 asserts a form exists | Clear | Clear. `f ≠ 0`, all n > 0 |
| Reciprocity, both directions | Clear. The trivial representation qualifies | Clear | "Almost all places" is standard; every-place version also given |
| `hasse_weil…` (read part) | Clear. ℙⁿ and elliptic curves qualify | Clear | Clear |
| `section_conjecture…` (read part) | Clear. Curve existence is asserted | Clear | Clear. A bijection |
| `p_curvature_theorem` | Clear. Trivial connection qualifies | Clear | Clear. An iff |
| `arthurForm`, `genericTempered` | Clear. Groups and spectrum asserted | Clear | Clear |
| `cusp_forms_are_covers`, `points_are_zeros…` | Guarded only by the file's own existence theorems | None seen | None seen |
| `shtukas_definition` | It is itself an existence claim | Not traced | Not traced |

### 8.1 Concrete witnesses

| Witness | Fits the exact hypotheses? | Basis |
|---|---|---|
| ζ | Yes, no hypotheses to meet | Literal |
| ℚ as `F` | Yes | Mathlib instance |
| Trivial character on GL₁ | Yes: `Hecke.one` (1638), `Hecke.cusp` (1651) | Uses target `instFactCharCusp` (4514) |
| Trivial Galois representation | Yes: continuous, unramified, de Rham | By hand |
| Elliptic curve, as a plane cubic with d = 1 | Yes for `IsVariety` | By hand |
| Genus ≥ 2 curve over K | Yes | Asserted in 37699 |
| Maass form with λ = 1/4 | Yes | Asserted in 25014 |
| Δ (weight 12) | Expected to give a cuspidal unitary π on GL₂ | **Not checked against the file's definitions** |

"Asserted" witnesses are themselves challenge theorems, so they depend on the kernel receipts.

### 8.2 Where definitions match and where they differ

**Match:**
- adelic GL_n and central character
- vanishing constant terms (8626)
- K-finite, 𝔷-finite automorphic forms of moderate growth (8621)
- Satake parameters
- Weil–Deligne representations (8061)
- local Langlands, characterised by L- and ε-factors of pairs, central character, twists and duals (8244)
- Deligne ε-factors (1359, 8232)
- de Rham by period-ring dimension
- étale cohomology and étale π₁
- Γ₀(N) Maass forms

**Differ in form, not in content that I could find:**
- Geometric Frobenius normalisation throughout.
- Isobaric families `Fam` and formal sums `Isob` replace automorphic representations of GL_n that are not cuspidal. Clauses in `words` relate the two.
- Cusp forms appear in two models, L² subspaces (678) and `Rep` (8638), also linked by clauses.
- `genus` is a cardinal rank of global Kähler differentials.
- Universe level 0 for fields and schemes.

**No textbook counterpart:** `World`, `Lin`, `Theta`, `Flow`, `Cover`, `Labels`, `HeightedPlaceSystem`, `Base`, `Extension`, `FormTower`, and the `Langlands` structure (20135), which is a candidate for the conjectural Langlands group.

## 9. Proof architecture

Read through `gh api`. This is an outline, not a proof check. File paths are from the repo.

1. `Results/Main.lean` takes the RH conjunct from `GaussianFoundations.Main.riemann`, which is `(Join.weilBound ℚ).zeta`.
2. **Final step, classical.** `WeilBound K` is a one-sided, square-root-error bound on sums over primes for each idele-class character. RH follows by a Landau positivity argument (`Hecke/Main.lean`). As described, this is a legitimate standard reduction.
3. **Core, new.** ℚ is treated as a function field over a "constant field" in a model where ranks are real numbers (`World`).
   - "Charged bit" combinatorial models are passed to an ultraproduct limit.
   - This yields a theta-type family of subspaces, then a curve (`CodesAndCurves/Main.lean`).
   - Riemann–Roch on that curve, and intersection theory for graphs of Frobenius translations on its square, give the inequality.
4. **In short:** Weil's proof for curves over finite fields, in Bombieri–Stepanov style, moved to a continuous-rank curve attached to a number field. Higher rank adds covers of this curve and their Galois theory, which is why "cusp forms are covers" is a headline.
5. `GaussianModel/Foundations/Integers/Nonvacuity` constructs the models.

**The crux to scrutinise** is step 3: existence of the model with enough exactness for both Riemann–Roch and the Hodge-index-type inequality. I did not verify it.

## 10. GitHub issues

Four open issues, no comments on any (12:41 UTC). None reports a mathematical problem.

| # | Title | Content |
|---|---|---|
| 4 | Verification files | Link to the MIT page |
| 3 | ? | "wondering who" |
| 2 | Readme should explain process | Asks about dates, anonymity, tools, prior work |
| 1 | Feature Request: Finish the Rest of Mathematics | Joke |

**Correction to the earlier worker report:** it identifies `constantterm` as Andrew Sutherland. Nothing supports that. His page refers to "the author" as a third party.

**From the MIT page:** 4 of 8 checks passed, 2 are running, 2 `con-ron` runs gave no verdict because the export is too large. Nothing was rejected. The build needed five source lines deleted (one `add_decl_doc`, four `#guard_msgs in #print axioms`), which the page says add or change no declaration.

## 11. Limits

- This is reading by one auditor. A subtle error in a helper definition could have been missed.
- Closures and leaves are textual approximations, not elaborated terms.
- Section 2 lists what was not traced.
- Truth of the theorems depends on kernel checks I did not run.

## 12. Next highest-value action

**Turn the faithfulness question into kernel-checked corollaries stated only in Mathlib's vocabulary.** For each headline, someone other than the author writes a short Lean file deriving a textbook statement with no custom definition in it. Any mismatch then shows up as a failed proof. In order of value:

1. GRH for Mathlib's Dirichlet L-functions. This closes the one bridge in section 3.2 that is not literal.
2. |τ(p)| ≤ 2p^{11/2} for Mathlib's Δ, from `ramanujan`. This also settles the Δ witness.
3. Modularity of one explicit elliptic curve, from `hasse_weil_smooth_proper`.

RH itself needs no such file: it is already stated in Mathlib's terms.

This needs Lean, so it must wait for the GPU job or another machine. Before any public statement, wait for `comparator` and Lean paranoid to finish. Without Lean, the best use of time is the untraced rows of section 2, starting with `functoriality_all_representations`.

## Appendix. Mathlib leaves for nine headline theorems

Textual resolution, over-approximate; short generic names may be false matches. Regenerate with `python3 -I -B gln_audit/audit_gln_challenge.py --mathlib <Mathlib dir>`.

Codes: **R** `grandRiemann` (286), **S** `ramanujan` (187), **Q** `eigenvalueOneQuarter` (339), **G** `galois_to_automorphic` (313), **A** `automorphic_to_galois` (302), **X** `section_conjecture_theorem` (323), **P** `p_curvature_theorem` (52), **H** `hasse_weil_smooth_proper` (349), **Z** `points_are_zeros_definition` (141). 674 distinct constants, grouped by the theorems that reach them.

- **RSQGAXPHZ:** `AddCommGroup`, `Field`, `Fintype`, `I`, `Matrix`, `Module`, `NumberField`, `Set`, `Subgroup`, `Submodule`, `Submodule.span`, `if`, `in`, `p`, `s`
- **RSQGAXHZ:** `AddSubgroup`, `Complex.exp`, `Continuous`, `Equiv.Perm`, `Finset.univ`, `Function.update`, `Group`, `IsCompact`, `MeasurableSpace`, `Module.finrank`, `Multiplicative`, `NNReal`, `Nat.card`, `Real.exp`, `Set.range`, `TopologicalSpace`, `abbrev`, `by`, `this`, `with`
- **RSQGAXPH:** `Algebra`, `CommRing`, `FiniteDimensional`, `Ideal`, `IsUnit`, `Matrix.of`
- **QGAXPHZ:** `CharZero`
- **RQGAXHZ:** `IsAlgClosed`, `map_smul`, `rank`
- **RQGXPHZ:** `map`
- **RSQGAHZ:** `AddCommMonoid`, `Antitone`, `Fintype.card`, `Monotone`, `monotone_id`
- **RSQGAXH:** `AddChar`, `Algebra.norm`, `Algebra.trace`, `AlgebraicClosure`, `Circle`, `Circle.exp`, `Complex.exp_ne_zero`, `ContDiffOn`, `ENNReal`, `Fact`, `Fin.revPerm`, `Finset`, `Finset.range`, `Function.update_of_ne`, `Ideal.absNorm`, `Ideal.span`, `IntermediateField`, `IsLocallyConstant`, `IsNilpotent`, `IsOpen`, `LinearMap.det`, `LinearMap.funLeft`, `LinearMap.ker`, `LinearMap.range`, `LinearMap.trace`, `LinearOrder`, `List`, `Matrix.ext`, `Matrix.isUnit_exp`, `Matrix.map_add`, `Matrix.map_mul`, `Matrix.mul_apply`, `Matrix.transpose_mul`, `Module.Basis`, `Module.End`, `Module.End.eigenspace`, `MonoidHom.inr`, `MonoidHom.pi`, `MulAction.stabilizer`, `Multiset`, `Nontrivial`, `NormedField`, `Pi.single_mul`, `QuotientGroup.mk`, `RCLike`, `Real.exp_ne_zero`, `Real.pi`, `Representation`, `RestrictedProduct`, `RestrictedProduct.single_mul`, `RingHom.mapMatrix`, `Set.finite_singleton`, `Set.univ`, `Subgroup.centralizer`, `Subgroup.closure`, `Subgroup.normalizer`, `TopologicalAbelianization`, `Units.map`, `Units.mk0`, `Valued`, `WithZero.exp`, `add_mul`, `by_cases`, `deriv`, `map_mul`, `mul_add`, `mul_zero`, `of`
- **SQGAXHZ:** `CompleteSpace`
- **QGAXHZ:** `Function.extend`, `Subring`
- **QGAXPH:** `Ideal.Quotient.mk`
- **RQAXPH:** `IsIntegral`
- **RQGAXH:** `AdicCompletion`, `AdicCompletion.evalₐ`, `ContinuousOn`, `FractionRing`, `Ideal.mem_comap`, `Ideal.mem_span_singleton_self`, `Ideal.quotientMap`, `Ideal.span_le`, `IsCompl`, `IsGalois`, `IsLocalization.lift`, `IsScalarTower.toAlgHom`, `IsUltrametricDist`, `Localization.Away`, `MulSemiringAction.toRingHom`, `PadicAlgCl`, `Perfection.map`, `PreTilt`, `RingHom.ker`, `TensorProduct.map`, `Units.val_mul`, `WittVector`, `WittVector.map`, `ZMod.castHom`, `cyclotomicCharacter`, `frobenius`, `integralClosure`, `map_one`
- **RQGAXP:** `Subalgebra`
- **RQGXHZ:** `Differentiable`, `HasProd`
- **RSQGAH:** `AddGroup`, `Complex.I`, `HasDerivAt`, `IsAbelianGalois`, `IsLocallyConstant.const`, `Matrix.reindexAlgEquiv`, `Module.End.IsSemisimple`, `MonoidHom.id`, `MonoidHom.inl`, `MonoidHom.mulSingle`, `Multiset.range`, `Multiset.replicate`, `Odd`, `PiTensorProduct.map`, `Polynomial`, `Real.cos`, `Real.sin`, `Representation.coind`, `Representation.directSum`, `SignType.sign`, `StarRing`, `Subgroup.inclusion`, `comm`, `mul_comm`, `smul_smul`
- **RSQGAX:** `MulAction.orbit`
- **RSQGPH:** `ZMod`
- **SQGAHZ:** `ENNReal.ofReal`
- **QGAXH:** `AbsoluteValue`, `AlgEquiv.restrictNormalHom`, `AlgEquiv.restrictScalars`, `AlgHom.id`, `Algebra.TensorProduct.map`, `Algebra.smul_def`, `Associated`, `CharP`, `Filter.atTop`, `Function.iterate_fixed`, `IsAdicComplete`, `IsDiscreteValuationRing`, `IsDiscreteValuationRing.not_a_field`, `IsDomain`, `IsFractionRing`, `IsLocalRing.ResidueField`, `IsLocalRing.maximalIdeal`, `IsLocalization.Away.algebraMap_isUnit`, `IsLocalization.liftAlgHom`, `IsNilpotent.exp`, `IsPrimitiveRoot`, `IsTopologicalRing`, `IsUnit.pow`, `MulSemiringAction`, `MulSemiringAction.toAlgAut`, `MulSemiringAction.toRingAut`, `NontriviallyNormedField`, `NontriviallyNormedField.ofNormNeOne`, `NormedField.toAbsoluteValue`, `OpenSubgroup`, `PadicInt.unitCoeff_spec`, `PerfectField`, `PerfectRing`, `RingHom.ext`, `Set.Ioo`, `Subring.closure`, `Topology.IsInducing`, `UniformSpace.Completion.map`, `Units.coeHom`, `Units.isUnit`, `Valuation`, `WittVector.equiv`, `continuousOn_univ`, `dvd_refl`, `map_natCast`, `map_pow`, `ne_of_lt`, `nhds`, `nonZeroDivisors`, `nonZeroDivisors.coe_ne_zero`, `norm_smul`, `one_lt_two`, `one_smul`, `spectralNorm.normedField`
- **RGAHZ:** `Commute`
- **RQGAH:** `Quaternion`, `finSigmaFinEquiv`, `from`, `mul_left_comm`
- **RQGAP:** `Algebra.adjoin`
- **RQGXH:** `CommRingCat.ofHom`, `Units.ext`, `Units.inv_mul`, `Units.mul_inv`, `mul_inv_rev`
- **RSAXZ:** `IsClosed`
- **RSQPZ:** `inductive`
- **RSQXH:** `IsTopologicalGroup`
- **RSQXZ:** `group`
- **SGAXH:** `Set.BijOn`
- **GXHZ:** `symm`
- **QGAH:** `LinearMap.eqLocus`
- **QGAX:** `AlgHom.commutes`
- **QGAZ:** `Isometry`
- **RGAH:** `Complex.cpow_intCast`, `IntermediateField.inclusion`, `MulEquiv.apply_symm_apply`, `mul_one`, `spectralNorm`
- **RGXH:** `CommRingCat.ofHom_comp`
- **RPHZ:** `MvPolynomial`
- **RQGH:** `conductor`
- **RSQH:** `Ideal.isMaximal_under_of_isIntegral_of_isMaximal`, `Module.Dual`, `Ring.ne_bot_of_isMaximal_of_not_isField`
- **RSQZ:** `Nat.Primes`, `unitary`
- **RSXH:** `borel`
- **RXHZ:** `IsConj`
- **RXPH:** `Int.castRingHom`
- **SQGA:** `Polynomial.C`, `Polynomial.X`
- **SQXH:** `IsOfFinOrder`
- **SQXZ:** `Set.Icc`
- **GAH:** `Function.Bijective`, `Localization`, `Module.End.maxGenEigenspace`
- **QGA:** `AdicCompletion.evalOneₐ`, `AdicCompletion.liftRingHom`, `Algebra.TensorProduct.includeRight`, `BDeRham`, `BDeRhamPlus`, `Ideal.Quotient.factorPow`, `Ideal.Quotient.lift`, `Ideal.le_comap_pow`, `Ideal.pow_right_mono`, `IsLocalization.Away.lift`, `IsLocalization.map`, `IsLocalization.map_eq`, `ModP`, `RingHom.comp_apply`, `Submonoid`, `Submonoid.closure`, `Submonoid.closure_le`, `Submonoid.powers`, `Submonoid.subset_closure`, `UniformSpace.Completion.mapRingHom`, `WittVector.fontaineTheta`, `WittVector.fromPadicInt`, `WittVector.teichmuller`, `fontaineThetaInvertP`
- **QGH:** `LSeries`, `LSeriesSummable`
- **RAH:** `Complex.mul_cpow_ofReal_nonneg`, `Complex.ofReal_mul`, `norm_mul`, `smul_mul_smul_comm`
- **RGH:** `CommRingCat`, `Ext`, `IsUnit.mk0`, `LinearMap.toMatrix`, `Localization.AtPrime`, `ModuleCat`, `ModuleCat.of`, `ModuleCat.ofHom`, `MvPolynomial.homogeneousSubmodule`, `PadicInt.toZModPow`, `PadicInt.zmod_cast_comp_toZModPow`, `pow_dvd_pow`
- **RQP:** `IsAlgebraic`
- **RQZ:** `Real.log`
- **RSQ:** `Matrix.specialUnitaryGroup`, `multiplicity`
- **RSX:** `CompactSpace`
- **RXH:** `T2Space`, `continuous_const`
- **RXZ:** `Disjoint`
- **SHZ:** `Dense`
- **SQZ:** `DifferentiableOn`
- **AH:** `Nat.log`
- **AX:** `List.TFAE`, `Subfield`
- **GA:** `Commute.all`, `IntermediateField.fixedField`, `IsLocalization.Away.lift_eq`, `IsLocalization.lift_eq`, `Polynomial.derivative`, `Polynomial.eval₂AlgHom`, `RingEquiv.ofBijective`, `Submonoid.closure_induction`
- **GH:** `IsPrimePow`, `Minimal`, `Set.ncard`
- **HZ:** `Finsupp`, `Pi.one_apply`
- **QA:** `add_mem`, `dvd_mul_right`
- **QX:** `PowerSeries.mk`
- **RA:** `MonoidHom.snd`
- **RH:** `Complex.Gammaℂ`, `Complex.Gammaℝ`, `IsLocalRing.residue`
- **RQ:** `BorelSpace`, `Set.finrank`, `Squarefree`
- **RS:** `Subgroup.center`
- **RX:** `MulAut`
- **RZ:** `Pairwise`, `image`
- **SQ:** `CongruenceSubgroup.Gamma0`, `CuspForm`, `DirichletCharacter`, `FractionalIdeal`, `FractionalIdeal.absNorm`, `FractionalIdeal.coeIdeal_ne_zero`, `FractionalIdeal.count`, `FractionalIdeal.spanSingleton`, `Laplacian`, `Nat.castRingHom`, `Pi.evalRingHom`, `Real.cosh`, `RingHom.fst`, `RingHom.snd`, `SpecialLinearGroup`, `Subgroup.closure_le`, `ZSpan.fundamentalDomain`, `fderiv`
- **SZ:** `InnerProductSpace`, `Measurable`, `NormedAddCommGroup`
- **XH:** `AlgebraicGeometry.Spec`, `MonoidAlgebra`
- **XP:** `Algebra.Smooth`, `IsScalarTower`, `LinearIndependent`, `PowerSeries`, `RatFunc`
- **XZ:** `Cardinal`, `Fintype.ofFinite`, `Module.rank`, `closure`, `le_rfl`, `mul_assoc`, `translate`
- **A:** `Complex.cpow_add`, `Complex.cpow_eq_zero_iff`, `Fintype.equivFin`, `IntermediateField.adjoin`, `Multiset.Rel`, `Units.val_mk0`
- **H:** `AddEquiv`, `AlgebraicGeometry.Scheme`, `CategoryTheory.Limits.pullback.snd`, `CommGroup`, `ComplexShape.up`, `DerivedCategory`, `DerivedCategory.Q`, `DerivedCategory.singleFunctor`, `DirectSum.component`, `Filter.cofinite`, `Fin.init`, `Finsupp.ext`, `Finsupp.notMem_support_iff`, `Finsupp.weight`, `Finsupp.weight_apply`, `HasDerivedCategory`, `HomologicalComplex.quasiIso`, `IsIdempotentElem`, `LinearEquiv.ofBijective`, `LinearEquiv.toModuleIso`, `LinearMap.BilinMap`, `LinearMap.congr_fun`, `LinearMap.id`, `LinearMap.mk₂`, `LinearMap.piMap`, `LinearMap.proj`, `LinearMap.toSpanSingleton`, `Localization.localRingHom`, `Matrix.diagonal`, `Matrix.kroneckerMap`, `Matrix.reindex`, `Module.Finite`, `ModuleCat.restrictScalars`, `Monoid`, `MvPolynomial.X`, `MvPolynomial.coeff_C`, `MvPolynomial.constantCoeff`, `Pi.mulSingle`, `Polynomial.aeval`, `Rep`, `TensorProduct.curry`, `TensorProduct.lift`, `eq_or_ne`, `extDeriv`, `finProdFinEquiv`, `irreducibleComponents`, `isClosed_of_mem_irreducibleComponents`, `smul_eq_mul`, `starRingEnd`, `topologicalKrullDim`
- **P:** `Algebra.EssFiniteType`, `Derivation`, `DualNumber`, `DualNumber.eps`, `IsTranscendenceBasis`, `KaehlerDifferential.D`, `Matrix.fromBlocks`, `MvPolynomial.aeval`, `Nat.Prime`, `PowerSeries.derivative`, `RatFunc.X`, `Set.MapsTo`, `SheafOfModules.IsFiniteType`, `SheafOfModules.IsLocallyFree`, `SheafOfModules.unit`
- **Q:** `AlgEquiv.commutes`, `ArithmeticFunction.zeta`, `ContDiffAt`, `DirichletCharacter.changeLevel`, `Fintype.piFinset`, `IsScalarTower.algebraMap_apply`, `Matrix.mulVec_add`, `Matrix.mulVec_smul`, `Matrix.one_fin_two`, `Matrix.single`, `ModularGroup.fd`, `PadicComplex.coe_eq`, `PowerSeries.C`, `PowerSeries.X`, `Sym`, `UpperHalfPlane.I`, `bound`, `fourier`, `mul_smul_comm`, `smul_add`, `toPrincipalIdeal`
- **R:** `AlgHom.ext`, `Algebra.ofId`, `ConjClasses`, `DFunLike.congr_fun`, `DifferentiableAt`, `DihedralGroup`, `IsProperMap`, `Matrix.unitaryGroup`, `Meromorphic`, `Metric.sphere`, `MonoidHom.fst`, `MulAction`, `MulEquiv.ext`, `NormedSpace.exp`, `Pi.evalMonoidHom`, `Polynomial.Chebyshev.U`, `Polynomial.nthRoots`, `RiemannHypothesis`, `SemidirectProduct`, `SemidirectProduct.inl`, `Subgroup.comap`, `Subgroup.connectedComponentOfOne`, `Subgroup.le_topologicalClosure`, `Subgroup.subtype`, `Submonoid.subtype`, `TopologicalSpace.MetrizableSpace`, `Unitary.star_mem`, `Unitary.toUnits`, `Units.inv_eq_of_mul_eq_one_right`, `alternatingGroup`, `connectedComponent`, `continuous_pi`, `continuous_subtype_val`, `defined`, `limit`, `meromorphicOrderAt`, `mul_inv_cancel`, `pow_add`, `pow_le_one₀`, `pow_mul`, `pow_right_comm`, `sSupIndep`, `two`
- **S:** `every`, `spectrum`
- **X:** `Abelianization`, `Abelianization.of`, `AlgebraicGeometry.GeometricallyConnected`, `AlgebraicGeometry.IsProper`, `AlgebraicGeometry.SmoothOfRelativeDimension`, `AnalyticOnNhd`, `CategoryTheory.Over`, `ClosedSubgroup`, `Continuous.subtype_mk`, `ContinuousMulEquiv.symm_apply_eq`, `DFunLike.ext`, `Equiv.toIso`, `FiniteIndexNormalSubgroup`, `Finsupp.mapDomain_comp`, `Finsupp.mapDomain_congr`, `FreeGroup`, `FreeGroup.of`, `Function.surjInv`, `GrpCat.ofHom`, `HahnSeries.C`, `IsGaloisGroup`, `IsLocalRing.closedPoint`, `IsPGroup`, `IsTopologicalGroup.continuous_conj`, `KaehlerDifferential.map`, `LaurentSeries`, `LaurentSeries.derivative`, `LinearMap.funLeft_apply`, `MonoidAlgebra.lift`, `MonoidAlgebra.mapDomain`, `MonoidAlgebra.mapDomainAlgHom`, `MonoidAlgebra.mapDomainRingHom`, `MonoidAlgebra.mapDomain_single`, `MonoidAlgebra.of`, `MulAut.conj`, `MulAut.conjNormal`, `MvPowerSeries`, `MvPowerSeries.map`, `NormedAlgebra`, `OpenNormalSubgroup`, `Pi.evalAlgHom`, `PowerSeries.coeff`, `PresentedGroup`, `PresentedGroup.of`, `PresentedGroup.toGroup`, `ProfiniteGrp`, `ProfiniteGrp.ProfiniteCompletion.completion`, `ProfiniteGrp.ProfiniteCompletion.eta`, `ProfiniteGrp.ProfiniteCompletion.lift`, `QuotientGroup.map`, `QuotientGroup.mk'`, `Ring`, `RingHom.pi`, `SMulCommClass`, `Set.image`, `SetLike`, `Subfield.closure`, `Subgroup.finiteIndex_of_finite_quotient`, `Subgroup.isClosed_topologicalClosure`, `Subgroup.isOpen_of_isClosed_of_finiteIndex`, `Subgroup.map`, `Subgroup.normalCore_isClosed`, `Subgroup.normalCore_normal`, `Subgroup.zpowers`, `TotallyDisconnectedSpace`, `Transcendental`, `ValuationSubring`, `algebraicClosure`, `circleMap`, `commutator`, `deck`, `finSumFinEquiv`, `genericPoint`, `iSupIndep`, `interior`, `isConj_iff`, `le_top`, `type`, `zpowersHom`
- **Z:** `AddMonoid`, `AddSubmonoid`, `BddAbove`, `BoundedOrder`, `Countable`, `CountableInterFilter`, `Equiv.prodAssoc`, `Equiv.prodComm`, `Filter`, `Filter.comap`, `Finset.sup`, `Finsupp.linearCombination`, `Finsupp.linearCombination_apply`, `Finsupp.single`, `Function.extend_def`, `Infinite`, `IsIsometricSMul`, `Lattice`, `LowerSemicontinuous`, `Matrix.one_apply`, `MeasurableSet`, `Metric.closedBall_mem_nhds`, `MetricSpace`, `MvPolynomial.eval`, `NumberField.HeightOneSpectrum.adicAbv`, `OpensMeasurableSpace`, `OrderBot`, `ProperSpace`, `Real.add_one_le_exp`, `Set.image2`, `Set.image_compl_eq`, `Set.image_image`, `Set.union_subset`, `StrictMono`, `UniformContinuous`, `WeierstrassCurve.Affine`, `analyticOrderAt`, `analyticOrderNatAt`, `bound'`, `completedRiemannZeta`, `continuous_inf`, `div_inf`, `div_nonneg`, `div_sup`, `exists_ne`, `iSup_le`, `iSup_le_iff`, `isClosed_Iic`, `isClosed_iff_frequently`, `map_mem_closure`, `map_mem_closure₂`, `measurableSet_Ici`, `measurableSet_Iic`, `measurable_unit`, `monoid`, `neg_add`, `on`, `rank_top`, `sheaf`, `subset_closure`, `sup_le`

