/- Reading edition
States the Prop-level interfaces of the theta height argument. These cover theta size
bounds, congruence summability, chart Jacobians, derivative transfer, relation
propagation, coset representatives, Galois compatibility, field discriminant bounds and
the final assemblies.
-/

import P.PureShimura.A.AnalyticAlgebraicAuxiliaryStatements
import P.PureShimura.F.FiniteSiegelCellCover
import P.PureShimura.Z.ZilberPinkStructuralHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H
open Siegel2.F (AlgNumbers definingIdealOver embed2)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)

def CoordSpace3 (P : ∀ (D : Datum2) (κ : Type) [Fintype κ], (Vec2 D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.IsAutomorphicForm 3 k fun y => θ y i) → P D κ θ 𝒯 k
def AdaptedProfileScheme : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → act2 γ y ∈ a.set →
  ‖act2 γ y‖ ≤ C * (1 + ‖y‖)
def DuplicationModelHeightLowerBound : Prop := ∀ (D : Datum2) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → Vec2 D.n ℝ → ℂ) (a : D.NilpotentConeData), 0 < M →
  (∀ i, D.IsAutomorphicForm M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def ThetaSizeBoundAssembly : Prop := DuplicationModelHeightLowerBound → AdaptedProfileScheme → ThetaRatioExponentialBounds
def DependencyBoundAssembly : Prop := F.CanonicalHeights2 → FiniteSiegelCellCover → AdaptedProfileScheme → ThetaRatioExponentialBounds → PowerGrowthBound
def SummableGramOverCongruence : Prop := ∀ D : Datum2, ∃ (e : ℕ) (u : D.level2 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.level2 3, blockMinGram D (act2 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def ExistsCommutingIdempotentInverse : Prop := ∀ (D : Datum2) U y₁, D.TorsionMatrixCompatibility U y₁ → ∀ y ∈ D.subspaceSlice U y₁, ∃ t, hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.subspaceSlice U y₁, t *ᵥ x ∈ D.subspaceSlice U y₁
def ChartTranslationJacobian : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D) t, hasFamilySizeWithAdvice D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.idx5 (t.map ofReal) (c.pt v) = 1
def combinedEvalFamily {D : Datum2} (c : ThetaCoordinateChange D) {s i ρ ρ' : ℕ} (g : Fin ρ → SquareMatrix D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ') (z : smallCols s → smallCols c.N) (μ : MultiIndex2 s i) : smallCols s → ℂ :=
  Sum.elim (fun a w => D.idx5 (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def ZeroEstimate2 : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D) U y₁, D.TorsionMatrixCompatibility U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → SquareMatrix D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.subspaceSlice U y₁, ∑ a, b a * D.idx5 (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.subspaceSlice U y₁, ∃ t, hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.subspaceSlice U y₁) → 1 ≤ x →
      (∀ j, DerivBounded A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖generalizedWronskian A (combinedEvalFamily c g P σ z) w‖ ^ 2 ≤ C * blockMinGram D y * x ^ e
def ThetaDecayBeatsPolynomial : Prop := CoordSpace3 fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.level2 3,
  thetaMonomialSum D θ 𝒯 y * ((1 + ‖act2 γ y‖) * (1 + ‖θ y‖ ^ 2 * blockMinGram D y ^ k)) ^ c ≤ C
def ThetaChartLocalInvertibility : Prop := CoordSpace3 fun D κ _ θ 𝒯 _ => ∀ (c : ThetaCoordinateChange D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, hasFamilySizeWithAdvice D t →
  r = ε * thetaMonomialSum D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖embed2 θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖embed2 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def GrowthStatement : Prop := CoordSpace3 fun D κ _ θ 𝒯 _ => ∀ (c : ThetaCoordinateChange D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, hasFamilySizeWithAdvice D t →
  ∃ (α : SquareMatrix D.n ℚ) (i₀ : κ), HasBoundedDenominator D q α ∧ (∀ j, ‖embed2 θ i₀ (modularAction D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : smallCols s → Fin s → smallCols s) (v : smallCols s → smallCols c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, DerivBounded A i (fun w' => embed2 θ i₀ (modularAction D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, DerivBounded A i (fun w' => v w' j - v₁ j) w x') ∧ thetaMonomialSum D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def BoundedResidueBasisDegree : Prop := ForAllThetaBases fun D _ κ _ θ => ∀ (c : ThetaCoordinateChange D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (embed2 θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (embed2 θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (embed2 θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ embed2 θ c₀ x = u) → embed2 θ c₀ (c.pt (ψ u)) = u
def LocalRelationPropagation : Prop := ForAllThetaBases fun D _ κ _ θ => ∀ (c : ThetaCoordinateChange D) s (η : κ → ℂ) (I : Fin s → κ) (z : smallCols s → smallCols c.N) c₁, ∀ p ∈ D.X, IntegralBasisChange η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → coefficientSpace η I (fun w => embed2 θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.TorsionMatrixCompatibility U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.subspaceSlice U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → SquareMatrix D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.idx5 (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.subspaceSlice U p, ∑ a, b a * D.idx5 (g a) x = 0
section
variable {D : Datum2} (C : D.ThetaFamilyData) (M : ℕ) {a : ℕ} (𝒜 : Fin a → SquareMatrix D.n ℚ)
def etaOfScale (c₀ : Fin (C.r M)) (x : Vec2 D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (embed2 (C.θ M) c₀ x) fun j => embed2 (C.θ 3) j.2.1 (modularAction D (𝒜 j.1) x) j.2.2
def GradingRep : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, HasBoundedDenominator D q (𝒜 i) ∧ HasBoundedDenominator D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.level2 M, ∃ δ ∈ D.level2 3, 𝒜 i * castMap2 γ = castMap2 δ * 𝒜 i
end
def stabilizes : Prop := ∀ (D : Datum2) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → GradingRep M 𝒜) ∧ ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i
def GaloisActionOnDomainPoints : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M a (𝒜 : Fin a → SquareMatrix D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, GradingRep M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.GaloisCompatibleData σ x x' u → sameValueAt M (u M) 1 → ∀ c₀ j, σ (etaOfScale C M 𝒜 c₀ x j) = etaOfScale C M 𝒜 c₀ x' j
def uniformGeneralTypeBound : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M a (𝒜 : Fin a → SquareMatrix D.n ℚ) c₀, GradingRep M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ combinedVector (etaOfScale C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ etaOfScale C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (embed2 (C.θ 3) c₁ p))) (etaOfScale C M 𝒜 c₀ p j)
def thetaRigidity : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.level2 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ errorSubspace C x O → C.θ M x c₀ ≠ 0 → C.θ M (act2 γ x) c₀ ≠ 0 →
    (∀ b, embed2 (C.θ M) c₀ x b ∈ O ∧ O.valuation (embed2 (C.θ M) c₀ (act2 γ x) b - embed2 (C.θ M) c₀ x b) < 1) → γ ∈ D.level2 M
def FrobeniusLiftStatement2 : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M a (𝒜 : Fin a → SquareMatrix D.n ℚ), GradingRep M 𝒜 → ∃ c : ℕ,
  ∀ y (k : ComplexSubfield) [NumberField k] (R : ℝ), C.Support2 k y → BadPrimesBound C k y R → ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : ComplexSubfield) (_ : NumberField k'), (∀ j, etaOfScale C M 𝒜 c₀ x j ∈ k') ∧
      MixedShimura2.Special2.logRootDiscriminant2 k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def ExistsAdaptedTranscendenceBasis : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ GradingRep M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ IntegralBasisChange (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    HasBoundedAuxiliaryFunction (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def AnalyticSideAssembly : Prop := WronskianDeterminant → WronskianNonvanishing → AnalyticCurveStatement → FunctionalTranscendence.PeriodCoordinateTopology → FunctionalTranscendence.DefiningMatrixHeightBound → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → EntrywiseAnalyticAt.automorphicFormsClosure → F.CanonicalHeights2 → MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums → SummableGramOverCongruence → ChartTranslationJacobian → ZeroEstimate2 → ThetaDecayBeatsPolynomial → GrowthStatement →
  BoundedResidueBasisDegree → LocalRelationPropagation → stabilizes → uniformGeneralTypeBound → ExistsAdaptedTranscendenceBasis
def ThetaRatioHeightAssembly : Prop := MixedShimura2.TaggedLimitProperty → MixedShimura2.Special2.GlobalSections2 → Siegel2.uniformHeightOrSubspace.galoisClosedDescent → ThetaMatrixArithmetic.IntegralScalingHeightBound → AuxiliaryHeightSublinear → ExistsAdaptedTranscendenceBasis → uniformGeneralTypeBound → FrobeniusLiftStatement2 → ∀ S, ThetaRatioHeightBound S

end PureShimura2.Z
