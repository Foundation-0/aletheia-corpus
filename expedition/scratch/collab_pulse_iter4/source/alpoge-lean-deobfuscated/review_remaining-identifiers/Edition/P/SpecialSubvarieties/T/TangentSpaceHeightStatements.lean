/- Reading edition
States the framework of bounded dyadic polynomials, tangent spaces to polynomial
relations, analytic arcs, and height bounds for theta values, packaged as propositions for
later proofs.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.P.PolynomialFlowForDeformedChartCoordinates
import P.MixedShimura.N.NormalizedHeightsOfChartCoordinates
import P.MixedShimura.L.LogarithmicJacobianHeightFramework
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.H
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval pderiv X rename)
open GrowthBounds (ScaleAtLeast65536 E slotDegree)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly coordinateRatio specializationData4 IsPlaneNorm analyticCurvesStayInSpecial DiagonalTorsion thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv)
open MixedShimura2.Special2.ResidueBox
open MixedShimura2.Special2.K (IsImplicitTangentFrame adjustedPlaceLogSum base_scale_input hFixed7)

def BoundedDyadicPoly {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ FrobeniusProjectiveFiltration.HasPermutationExpansion P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def boundedVanishingPolynomials (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | BoundedDyadicPoly N f ∧ aeval x f = 0}
def coordWeight (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def ThetaSpecialSetSpecification (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, coordWeight y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [coordWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [coordWeight]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [coordWeight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev restrictedTangentSpace (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := ThetaSpecialSetSpecification (boundedVanishingPolynomials N x) c x
structure termModel (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : FrobeniusProjectiveFiltration.Indep (fun i : I => x i) Z
  sz : ∀ j, FrobeniusProjectiveFiltration.HasPermutationExpansion (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : ComplexSubfield}
def permutationTags (x : ι → k) : ι → ℂ := fun i => x i
def HasAnalyticArc2 (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = permutationTags x ∧
  HasDerivAt y (permutationTags v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ boundedVanishingPolynomials N x, aeval (y s) f = 0
def HasTangentSpecialization (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ restrictedTangentSpace N x c, HasAnalyticArc2 N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (permutationTags x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (permutationTags x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ boundedVanishingPolynomials N x, aeval y f = 0) ∧
    Module.finrank k (restrictedTangentSpace N x c) ≤ Module.finrank ℂ (ThetaSpecialSetSpecification (boundedVanishingPolynomials N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ ThetaSpecialSetSpecification (boundedVanishingPolynomials N x) c y, coordWeight y v f = 0
variable [NumberField k]
def partialHeight (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, boundedNormalizedHeight (x i)
def heightBound12 (N : ℕ) (x : ι → k) (c : Finset ι) (isGood : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (size2 : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (restrictedTangentSpace N x c) → (∀ i, d i ∈ restrictedTangentSpace N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, size2 j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ isGood O → v (x (m j)) = 1) ∧ ∀ E R, QuasiUltrametricBound v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        IsBoundedMonomial3 v (normalizedDerivativeEntry size2 (x ∘ m) fun i j => d i (m j)) (wtPrime v size2 (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      boundedNormalizedHeight (y / y') ≤ a * Y + n * (ht t + 1)
structure TangentHeightBounds (N : ℕ) (x : ι → k) (c : Finset ι) (isGood : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  core9 : HasTangentSpecialization N x c
  fr : heightBound12 N x c isGood Y
  zero : restrictedTangentSpace N x c = ⊥ → ht x ≤ slotDegree 5 N * Y
end
structure AdmissibleGrowth2 (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  slotDegree : ∀ X, slotDegree 9 X ≤ G X
def LinearFormsHeightBound (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), ScaleAtLeast65536 Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, FrobeniusProjectiveFiltration.HasPermutationExpansion (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), IsImplicitTangentFrame ρ x v → FrobeniusProjectiveFiltration.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, base_scale_input x v (a w) ≠ 0) → (∀ w, base_scale_input x v (b w) ≠ 0) →
      adjustedPlaceLogSum (base_scale_input x v) (fun I s => hFixed7 (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def DyadicPolyClosure : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (BoundedDyadicPoly a f → a ≤ b → BoundedDyadicPoly b f) ∧
  (BoundedDyadicPoly a f → BoundedDyadicPoly b f' → BoundedDyadicPoly (a + b) (f * f')) ∧ (BoundedDyadicPoly a f → BoundedDyadicPoly a f' → BoundedDyadicPoly (a + 1) (f + f') ∧ BoundedDyadicPoly (a + 1) (f - f')) ∧
  (∀ i, BoundedDyadicPoly 1 (X i : MvPolynomial σ ℚ) ∧ (BoundedDyadicPoly a f → BoundedDyadicPoly (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → BoundedDyadicPoly a (n : MvPolynomial σ ℚ)) ∧ BoundedDyadicPoly 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), BoundedDyadicPoly a f → BoundedDyadicPoly a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, BoundedDyadicPoly a (F i)) → BoundedDyadicPoly (a + t.card) (∑ i ∈ t, F i) ∧
    BoundedDyadicPoly (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion P a (2 ^ a) → BoundedDyadicPoly a (MvPolynomial.map (Int.castRingHom ℚ) P)
def TangentSpaceFunctoriality : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : ComplexSubfield) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, HasAnalyticArc2 N x c v → v ∈ restrictedTangentSpace N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ restrictedTangentSpace N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ restrictedTangentSpace N' x' c', v ∘ e ∈ restrictedTangentSpace N x c) ∧
    (∀ v, HasAnalyticArc2 N' x' c' v → HasAnalyticArc2 N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ restrictedTangentSpace N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ restrictedTangentSpace N' x' c', v ∘ e = 0 → v ∘ e' ∈ restrictedTangentSpace N x c
def PowerGrowthBound : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  ScaleAtLeast65536 s → c ⊆ b → (∀ n, slotDegree 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, termModel x c b (slotDegree 1 (f^[i] s)) (f^[i + 1] s) I p
def AnalyticParametrizationExists : Prop := ∀ (ι : Type) [Fintype ι] (k : ComplexSubfield) (x : ι → k) c b (σ Z : ℕ) I p, ScaleAtLeast65536 σ → Fintype.card ι ≤ σ →
  slotDegree 6 σ ≤ Z → termModel x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = permutationTags x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ boundedVanishingPolynomials σ x, aeval (η t) f = 0
def TangentCoordinateProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : ComplexSubfield) (x : ι → k) c b (σ Z : ℕ) I p, ScaleAtLeast65536 σ →
  Fintype.card ι ≤ σ → slotDegree 6 σ ≤ Z → termModel x c b σ Z I p → HasTangentSpecialization σ x c ∧ Module.finrank k (restrictedTangentSpace σ x c) = (I \ c).card ∧
    (∀ v ∈ restrictedTangentSpace σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ restrictedTangentSpace σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def HeightBoundFromModel : Prop := ∀ (ι : Type) [Fintype ι] (k : ComplexSubfield) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, ScaleAtLeast65536 σ →
  Fintype.card ι ≤ σ → termModel x c b σ Z I p → ht x ≤ slotDegree 4 σ * (partialHeight x I + 1)
def NumberFieldTangentHeightBound : Prop := ∀ G, AdmissibleGrowth2 G → LinearFormsHeightBound G → ∀ (ι : Type) [Fintype ι] (k : ComplexSubfield) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p isGood
  (t : ℝ), ScaleAtLeast65536 σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → termModel x c b σ (G Z) I p → LaurentPoly k isGood t →
    heightBound12 σ x c isGood (2 * ht x / Z + G Z * (logRootDiscriminant2 k + Module.finrank ℚ k) + t + 2 * partialHeight x c + σ)
def IteratedHeightBound : Prop := ∀ G, AdmissibleGrowth2 G → LinearFormsHeightBound G → ∀ (ι : Type) [Fintype ι] (k : ComplexSubfield) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) isGood (t h : ℝ), ScaleAtLeast65536 s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → LaurentPoly k isGood t → partialHeight x b ≤ h + partialHeight x c →
  (∀ v ∈ restrictedTangentSpace s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → partialHeight x c + (logRootDiscriminant2 k + t + Module.finrank ℚ k) ≤ Y → TangentHeightBounds σ x c isGood Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (partialHeight x c + (logRootDiscriminant2 k + t + Module.finrank ℚ k))
def boundedPrimitiveElementStatement : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : ComplexSubfield) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), HasTangentSpecialization N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ restrictedTangentSpace N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ restrictedTangentSpace N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (restrictedTangentSpace N x c) ≤ Module.finrank k (restrictedTangentSpace N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ BoundedDyadicPoly N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = permutationTags (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ boundedVanishingPolynomials N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def DyadicPolyValueBound : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  ScaleAtLeast65536 N → Fintype.card σ ≤ N → BoundedDyadicPoly N f → QuasiUltrametricBound v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ slotDegree 3 N
def KernelVectorOrRightInverse : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def ThetaNullRelationsExist : Prop := ∀ g M R, 4 ∣ M → 0 < M → ScaleAtLeast65536 R → g ≤ R → M ≤ R → ∀ (Z : Set (LayeredIndex g M)) (c₀ : LayeredIndex g M),
  ∃ (𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) (W : LayeredIndex g M → frameCoordinateAndSubspaceBounds g M), (∀ c, BoundedDyadicPoly (slotDegree 5 R) (W c) ∧ ∀ a b, BoundedDyadicPoly (slotDegree 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z → ThetaDerivativePolynomialIdentities τ c₀ 𝒟 W
def DerivativeCoefficientExpansion : Prop := ∀ g M R, 4 ∣ M → 0 < M → ScaleAtLeast65536 R → g ≤ R → M ≤ R → ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) (c₀ c₁ : LayeredIndex g M)
  (z : Fin g → ℂ) (u x : LayeredIndex g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), Special2.seq2 M ∈ k → thetaConstantAtLevel M τ c₀ ≠ 0 → thetaCharAtLevel M τ c₁ z ≠ 0 →
  QuasiUltrametricBound v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = valueRatio M c₀ τ c ∧ (x c : ℂ) = thetaCharAtLevel M τ c z / thetaCharAtLevel M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : LayeredIndex g M → LayeredIndex g M → k, (∀ b c, v (A b c) ≤ E ^ slotDegree 5 R) ∧
      ∀ w b, thetaRatioDirectionalDeriv M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * thetaRatioDirectionalDeriv M τ c₁ z w c
def TangentDeformationExists : Prop := ∀ g M, logT 7 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ T ∈ siegelBlockMatrices g r, ∀ (c₀ : UpperIndex r → LayeredIndex g M) (k : ComplexSubfield)
  (x v : Option (PreservesUpper g r M) → k) (c : Finset (Option (PreservesUpper g r M))), (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = Special2.seq2 M →
  (∀ p, (x (some p) : ℂ) = MixedShimura2.co M T p / MixedShimura2.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  HasAnalyticArc2 (E 10 R) x c v → ∃ Δ : CoordinateFamily (g + r), Δ.IsSymm ∧ tau2 Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = thetaRatioDirectionalDeriv M (tau2 T) (c₀ p.1) (localLift T p.1) (localLift Δ p.1) p.2
def WeightLatticeBasis : Prop := ∀ r R (𝔲 : MixedShimura2.Sub r) (s : Finset (Special2.weights5 r)), ScaleAtLeast65536 R → r ≤ R → SpannedByBounded 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => Special2.pairIndicatorQuadraticValue S.1 m.1) → ∃ (n : ℤ) (e : Special2.weights5 r → UpperIndex r → ℤ), n ≠ 0 ∧ n.natAbs ≤ slotDegree 5 R ∧
    (∀ μ, IsBalancedRelation 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ slotDegree 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, IsBalancedRelation 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def MonomialInvarianceUnderFlow : Prop := ∀ g r M (𝔲 : MixedShimura2.Sub r) (D : AsympMonotone g r M 𝔲) R, ScaleAtLeast65536 R → HasBoundedPresentation D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : UpperIndex r → LayeredIndex g M), RankPresentation R 𝒢 → ∃ e : Fin D.n → UpperIndex r → ℤ, (∀ i, IsBalancedRelation 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a, (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r),
      Δ.IsSymm → tau2 Δ = 0 → S.IsSymm → analyticCurvesStayInSpecial 𝔲 (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) T →
      (∀ f ∈ boundedVanishingPolynomials (slotDegree 2 R) (Sum.elim a (hNormSmul c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → UpperIndex r → ℤ), (∀ χ, IsBalancedRelation 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul c₀ e' (arithmetic_action_preserves_curve T Δ S s) j = hNormSmul c₀ e' T j
def ThetaNullHeightBound2 : Prop := ∀ g M, logT 7 g M → ∀ R, layeredSizeAtMost g 0 M R → ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) [NumberField k] (y : LayeredIndex g M × LayeredIndex g M → k),
  Special2.seq2 M ∈ k → (∀ c, (y c : ℂ) = coordinateRatio (thetaConstantAtLevel M τ) c) → ht y ≤ E 20 R * (logRootDiscriminant2 k + Module.finrank ℚ k)
def InvariantCoordinateProductMemField : Prop := ForAllBoundedModels2 7 fun g r M 𝔲 D _ => ∀ T ∈ siegelBlockMatrices g r, ∀ (k : ComplexSubfield) (e : PreservesUpper g r M → ℤ), Special2.seq2 M ∈ k →
  (∀ i, coordinateRatio (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (Special2.pairIndicatorQuadraticValue S) = 0) → ∏ j, MixedShimura2.co M T j ^ e j ∈ k

end ZilberPink3.H
