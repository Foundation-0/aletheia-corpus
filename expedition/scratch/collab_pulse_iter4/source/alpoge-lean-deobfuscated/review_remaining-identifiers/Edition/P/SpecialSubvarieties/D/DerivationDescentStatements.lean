/- Reading edition
Defines local analytic tangent curves, tangent deformation forms and a data structure for
matrix traced heights, stating derivation lift, descent, vanishing and height-gap
properties.
-/

import P.SpecialSubvarieties.T.TangentSpaceHeightStatements
import P.SpecialSubvarieties.B.BoundedTangentSpacesAndLocalCharts

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval)
open GrowthBounds (ScaleAtLeast65536 E slotDegree)
open MixedShimura2.Special2 (ComplexSubfield ht logRootDiscriminant2 LaurentPoly weights5 thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (BoundedDyadicPoly permutationTags)

def LocalModelGrowth {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, Condition Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def realPeriodCoords {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ extendIndex I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ extendIndex I j) (MvPolynomial.pderiv none (P j))
def PrimeToPTorsionGeneration : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  LocalAlgebraicChart Y Z z I P → ScaleAtLeast65536 Y → Fintype.card ι ≤ Y → slotDegree 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, Condition Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, coordWeight MvPolynomial.X 𝒟 (MvPolynomial.rename (extendIndex I j) (P j)) ∈ q) →
      ∀ f ∈ q, coordWeight MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ extendIndex I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ extendIndex I j) (MvPolynomial.pderiv none (P j))) * coordWeight y (realPeriodCoords y I P s) f
def localAnalyticTangent : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : ComplexSubfield) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  HasLocalProductExpansion X Y (Sum.elim κ x) → ∀ v ∈ relativeTangent (slotDegree 4 X) κ x, LocalModelGrowth Y (permutationTags κ) (permutationTags x) (permutationTags v)
def derivationCurveVanishing : Prop := ∀ (ι : Type) [Fintype ι] (k : ComplexSubfield) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), HasLocalProductExpansion X Y z →
  (∀ j, Condition Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ tangentSpace3 (slotDegree 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = permutationTags z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, Condition Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def tangentDeformationForm (N : ℕ) (T : CoordinateFamily (g + r)) (c₀ : UpperIndex r → LayeredIndex g M) : Prop := ∀ v : PreservesUpper g r M → ℂ,
  LocalModelGrowth N (fun o : Option (LayeredIndex g M) => o.elim (Special2.seq2 M) (valueRatio M (c₀ none) (tau2 T)))
    (fun p => MixedShimura2.co M T p / MixedShimura2.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : CoordinateFamily (g + r), Δ.IsSymm ∧ tau2 Δ = 0 ∧ ∀ p, v p = thetaRatioDirectionalDeriv M (tau2 T) (c₀ p.1) (localLift T p.1) (localLift Δ p.1) p.2
def TangentDeformationExists : Prop := ∀ g M, logT 7 g M → ∀ r R, layeredSizeAtMost g r M R → ∀ T ∈ siegelBlockMatrices g r, ∀ c₀ : UpperIndex r → LayeredIndex g M,
  (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) → tangentDeformationForm (E 10 R) T c₀
def heightBound12 {ν : Type} {k : ComplexSubfield} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (isGood : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (size2 : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, size2 j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ isGood O → v (x j) = 1) ∧ ∀ E R, QuasiUltrametricBound v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      IsBoundedMonomial3 v (normalizedDerivativeEntry size2 x d) (wtPrime v size2 x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → boundedNormalizedHeight (y / y') ≤ a * Y + n * (ht t + 1)

abbrev NonvanishingCoordinateChoice (M : ℕ) (T : CoordinateFamily (g + r)) := {c : UpperIndex r → LayeredIndex g M // ∀ o, MixedShimura2.co M T (o, c o) ≠ 0}
instance (T : CoordinateFamily (g + r)) : Fintype (NonvanishingCoordinateChoice M T) := Fintype.ofFinite _
structure KernelTestBounds (g r M : ℕ) (k : ComplexSubfield) (X α : Type) where
  T : CoordinateFamily (g + r)
  c₀ : NonvanishingCoordinateChoice M T
  e : X → UpperIndex r → ℤ
  𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M
  W : LayeredIndex g M → frameCoordinateAndSubspaceBounds g M
  a : α → k
  ζ : k
  u : LayeredIndex g M → k
  x : NonvanishingCoordinateChoice M T × (PreservesUpper g r M ⊕ X) → k
  A : UpperIndex r → LayeredIndex g M → LayeredIndex g M → k
  isGood : ValuationSubring ℂ → Prop
namespace KernelTestBounds
variable {k : ComplexSubfield} {X α : Type} [Fintype X] [Fintype α] (D : KernelTestBounds g r M k X α)
abbrev tailIndices := NonvanishingCoordinateChoice M D.T × (PreservesUpper g r M ⊕ X)
abbrev Φ := NonvanishingCoordinateChoice M D.T × X
def extendedParameters2 : α ⊕ Option (Fin 4 × LayeredIndex g M) → k := Sum.elim D.a (thetaPolynomialInputs D.ζ D.u 0 0)
def SampleDomain (v : D.tailIndices → k) (p : PreservesUpper g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def logarithmicCoordinate (v : D.tailIndices → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def correctedLogDerivative (δ : D.tailIndices → k) (φ : D.Φ → k) (c : NonvanishingCoordinateChoice M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (thetaPolynomialInputs D.ζ D.u (fun b => D.SampleDomain δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def IsCompatibleTangentLift (v : D.tailIndices → k) (Δ : CoordinateFamily (g + r)) : Prop := Δ.IsSymm ∧ tau2 Δ = 0 ∧ ∀ c : NonvanishingCoordinateChoice M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = thetaRatioDirectionalDeriv M (tau2 D.T) (c.1 p.1) (localLift D.T p.1) (localLift Δ p.1) p.2) ∧
  ∀ χ, (D.logarithmicCoordinate v (c, χ) : ℂ) = ∑ o, D.e χ o * correctedThetaLogDeriv M D.T Δ (c.1 o) o 0 0
def IsBoundedChart (v : AbsoluteValue k ℝ) (c : NonvanishingCoordinateChoice M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure withinBounds (N : ℕ) : Prop where
  hundred_le_lam : ScaleAtLeast65536 N
  card : 2 * Fintype.card D.tailIndices + Fintype.card (α ⊕ FlowVariable g r M X) ≤ N
  mem : D.T ∈ siegelBlockMatrices g r
  ζ : (D.ζ : ℂ) = Special2.seq2 M
  u : ∀ c, (D.u c : ℂ) = valueRatio M (D.c₀.1 none) (tau2 D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = hNormSmul c.1 D.e D.T j
  aevalTower_aeval_scaled : ThetaDerivativePolynomialIdentities (tau2 D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, BoundedDyadicPoly N (D.W c) ∧ ∀ a b, BoundedDyadicPoly N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (weights5 r)) (b : weights5 r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 o) (localLift D.T o) w c
  tan : tangentDeformationForm N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, QuasiUltrametricBound v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.IsBoundedChart v c →
    ∃ A : LayeredIndex g M → LayeredIndex g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * thetaRatioDirectionalDeriv M (tau2 D.T) (c.1 o) (localLift D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.IsBoundedChart v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.isGood O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r), Δ.IsSymm → tau2 Δ = 0 → S.IsSymm →
    (∀ f, Condition N f → aeval (Sum.elim (permutationTags D.a) (hNormSmul D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (permutationTags D.a) (hNormSmul D.c₀.1 D.e (arithmetic_action_preserves_curve D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul D.c₀.1 D.e (arithmetic_action_preserves_curve D.T Δ S s) j = hNormSmul D.c₀.1 D.e D.T j
end KernelTestBounds
def IsChartPreimage (P : ∀ {g r M : ℕ} {k : ComplexSubfield} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    KernelTestBounds g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : ComplexSubfield) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : KernelTestBounds g r M k X α) N (κ : γ → k), D.withinBounds N → Set.range D.extendedParameters2 ⊆ Set.range κ → P D N κ
def torus_fixed_point_tangent_eigenvalues : Prop := IsChartPreimage fun D N κ => ∀ X Y, N ≤ X → HasLocalProductExpansion X Y (Sum.elim κ D.x) → ∀ v ∈ relativeTangent (slotDegree 4 X) κ D.x, ∃ Δ, D.IsCompatibleTangentLift v Δ
def derivationLiftStatement : Prop := IsChartPreimage fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ relativeTangent Y κ D.x → D.IsCompatibleTangentLift δ Δ → Set.range κ ∪ Set.range (D.SampleDomain δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.tailIndices → k) φ ∈ relativeTangent (slotDegree 9 Y) κ' (Sum.elim D.x (D.logarithmicCoordinate δ)) →
    (fun j : D.tailIndices => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ relativeTangent Y κ D.x
def periodSymmetricDescent : Prop := IsChartPreimage fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.IsCompatibleTangentLift δ Δ → Set.range (D.SampleDomain δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ relativeTangent (slotDegree 9 N) κ (Sum.elim D.x (D.logarithmicCoordinate δ)) → ∃ S : CoordinateFamily r, S.IsSymm ∧ ∀ c χ, (D.correctedLogDerivative δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (thetaDirectionalDerivLogDeriv M (tau2 D.T) (D.c₀.1 none) 0 (localLift Δ o) + 2 * Real.pi * I * (2 * halfQuadraticForm S o))
def LieEnvelopeDimensionCondition : Prop := IsChartPreimage fun D N κ => ∀ X Y δ Δ φ, slotDegree 9 N ≤ X → HasLocalProductExpansion X Y (Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ))) → D.IsCompatibleTangentLift δ Δ →
  Set.range (D.SampleDomain δ) ∪ Set.range (D.correctedLogDerivative δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ relativeTangent (slotDegree 4 X) κ (Sum.elim D.x (D.logarithmicCoordinate δ)) → δ = 0
def KernelTestBounds.HasIdentityMinor {k : ComplexSubfield} {X α : Type} (D : KernelTestBounds g r M k X α) {ρ : ℕ} (d : Fin ρ → D.tailIndices → k) : Prop :=
  ∃ I : Fin ρ → PreservesUpper g r M, (Matrix.of fun j i => D.SampleDomain (d i) (I j)) = 1
def ZetaTheory : Prop := IsChartPreimage fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.tailIndices → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.IsCompatibleTangentLift v Δ) → heightBound12 W D.x D.isGood Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.SampleDomain δ = 0 ∧ D.correctedLogDerivative δ 0 D.c₀ = 0 ∧ ht (D.logarithmicCoordinate δ) ≤ slotDegree 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.tailIndices → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.HasIdentityMinor d ∧ ht (D.SampleDomain (d 0)) ≤ slotDegree 9 N * Y
def BoundedProjectorRealization : Prop := IsChartPreimage fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.tailIndices ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.tailIndices → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.IsCompatibleTangentLift (d i) Δ) → D.HasIdentityMinor d → Set.range (D.SampleDomain (d 0)) ⊆ Set.range κ →
  (∀ c, D.correctedLogDerivative (d 0) (φ 0) c = D.correctedLogDerivative (d 0) (φ 0) D.c₀) → heightBound12 W (Sum.elim D.x (D.logarithmicCoordinate (d 0))) D.isGood Y → ht κ + 1 ≤ Y →
    ht (D.correctedLogDerivative (d 0) (φ 0) D.c₀) ≤ slotDegree 9 N * Y
def uniformLevelBound : Prop := IsChartPreimage fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, LaurentPoly k D.isGood t →
  ht D.x ≤ E 3 N * (ht D.extendedParameters2 + (logRootDiscriminant2 k + t + Module.finrank ℚ k))
def uniformFromCore : Prop := uniformLevelBound → FiniteDegreeReductionBound

end ZilberPink3.matrixTracedHeight
