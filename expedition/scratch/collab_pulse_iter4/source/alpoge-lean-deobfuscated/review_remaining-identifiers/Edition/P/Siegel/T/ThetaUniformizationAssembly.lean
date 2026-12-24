/- Reading edition
Defines theta series with characteristics, their gradient sums and moderate-growth
analytic functions on Siegel space, states the analytic, modular and algebraicity inputs,
and combines them to obtain frame charts and the standard uniformization.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def thetaTerm7 (τ : CoordinateFamily g) (y : hNLeMul3 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def complexEquality (τ : CoordinateFamily g) (y : hNLeMul3 g → ℂ) : ℂ := ∑' n, thetaTerm7 τ y n
def thetaGradient (τ : CoordinateFamily g) (y : hNLeMul3 g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thetaTerm7 τ y n
def SizeAtMost2 (v : Point3 g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def IsModerateGrowth (F : Point3 g → ℂ) : Prop := AnalyticOnNhd ℂ F (heightSubmodule g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ heightSubmodule g, ∀ X : ℝ, 1 ≤ X → SizeAtMost2 v X → ‖F v‖ ≤ C * X ^ n
def SampleDomain (M : ℕ) (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) : Set (Point3 g) :=
  {v ∈ heightSubmodule g | thetaConstantAtLevel M (sym v) c₀ ≠ 0 ∧ ratIndicator M T (sym v) ≠ 0}
def thetaCoordinates3 (M : ℕ) (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) (v : Point3 g) (j : Option (LayeredIndex g M)) : ℂ :=
  j.elim (thetaConstantAtLevel M (sym v) c₀ ^ 4 ^ g / ratIndicator M T (sym v)) (valueRatio M c₀ (sym v))
def IsStandardUniformization {M : ℕ} (U : Uniform2 g (Option (LayeredIndex g M))) (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) : Prop :=
  U.Γ = diagonal_equalizer_stable g M ∧ U.Ω = SampleDomain M c₀ T ∧ U.x = thetaCoordinates3 M c₀ T
variable {m : Type} [Fintype m]
structure AdmissibleFunctionAlgebra (U : Uniform2 g m) (f : archimedeanSum g → m) (𝓜 : Subalgebra ℂ (Point3 g → ℂ)) : Prop where
  hAnalytic2 : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  shiftDerivation : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act5 γ v) = φ v) → isAlgebraicOver U.Ω (fun v p => U.x v (f p)) φ
  exists_poly_eval_ne_zero : ∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure ComplexSubfield (U : Uniform2 g m) (𝓜 : Subalgebra ℂ (Point3 g → ℂ)) (v1 : Point3 g) (X : archimedeanSum g → Point3 g → Point3 g)
    (G : Point3 g → MatrixFamily g ℂ) : Prop where
  mulVec_mem_of_mem_product : ∀ p q, (fun v => X p v q) ∈ 𝓜
  hGMem9 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  vectorFieldEquivariant : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (act5 γ) v (X p v) = X p (act5 γ v)
  stab : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (act5 γ v) = ε • (repMatrix ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def ExpSeriesAnalyticity : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def ThetaAnalyticProperties : Prop := ∀ g : ℕ, (∀ (τ : CoordinateFamily g) (y : hNLeMul3 g → ℚ), exceptionRateNNReal τ y = complexEquality τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ heightSubmodule g, ∀ y : hNLeMul3 g → ℂ, AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => complexEquality (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => thetaGradient (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (complexEquality (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : CoordinateFamily g) *ᵥ thetaGradient (sym v) y + (complexEquality (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      thetaGradient (sym v) (y + fromRows (sym v) (1 : CoordinateFamily g) *ᵥ t) = κ • (thetaGradient (sym v) y - complexEquality (sym v) y • t)
def ThetaAnalyticFromExpSeries : Prop := ExpSeriesAnalyticity → ThetaAnalyticProperties
def ThetaModerateGrowth : Prop := ∀ (g : ℕ) (y : hNLeMul3 g → ℚ), IsModerateGrowth (fun v : Point3 g => exceptionRateNNReal (sym v) y) ∧
  ∀ j, IsModerateGrowth fun v : Point3 g => thetaGradient (sym v) (fun i => (y i : ℂ)) j
def ThetaGrowthFromAnalytic : Prop := ThetaAnalyticProperties → ThetaModerateGrowth
def RationalVanishingIdentity : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def ModerateGrowthSubalgebra : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (Point3 g → ℂ), (∀ F, F ∈ 𝓗 ↔ IsModerateGrowth F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def GrowthSubalgebraFromAction : Prop := hJCube → ModerateGrowthSubalgebra
def SizeBoundsUnderAction : Prop := ∀ g : ℕ, (∀ γ : SubFamily g, ∃ C : ℝ, ∀ v ∈ heightSubmodule g, ∀ X : ℝ, 1 ≤ X → SizeAtMost2 v X → SizeAtMost2 (act5 γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : CoordinateFamily g, IsReduced3 c τ → SizeAtMost2 (upperTriangularCoords τ) (C * (1 + imaginaryTrace τ))
def SizeBoundsFromInputs : Prop := hLambdaBounds → hJCube → SizeBoundsUnderAction
def periodicity : Prop := ∀ (g L : ℕ) (τ : CoordinateFamily g) (y k : hNLeMul3 g → ℤ), 0 < L →
  complexEquality τ (fun i => (y i : ℂ) / L + 2 * L * k i) = complexEquality τ (fun i => (y i : ℂ) / L) ∧
  thetaGradient τ (fun i => (y i : ℂ) / L + 2 * L * k i) = thetaGradient τ fun i => (y i : ℂ) / L
def transformLaw : Prop := ∀ (g : ℕ) (γ : SubFamily g), CongruentMod 4 γ.1 1 → ∀ v ∈ heightSubmodule g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : hNLeMul3 g → ℂ,
  complexEquality (sym v) y = κ * complexEquality (sym (act5 γ v)) (repMatrix ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ thetaGradient (sym v) y = κ • thetaGradient (sym (act5 γ v)) (repMatrix ℂ γ *ᵥ y)
def ThetaTransformationFromInputs : Prop := GaloisCompositionAndLevelFourAction → hLambdaBounds → ActionCocycleIdentities → ThetaAnalyticProperties → RationalVanishingIdentity → transformLaw
def nondegeneracy2 : Prop := ∀ g : ℕ, ∀ v ∈ heightSubmodule g, (∃ y, exceptionRateNNReal (sym v) y ≠ 0) →
  ∃ y : Fin g → hNLeMul3 g → ℚ, (of fun j a => thetaGradient (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def GradientNondegeneracyFromInputs : Prop := ThetaAnalyticProperties → RationalVanishingIdentity → nondegeneracy2
def detRelation : Prop := ∀ (g : ℕ) (y₀ : hNLeMul3 g → ℚ), ∀ v1 ∈ heightSubmodule g, exceptionRateNNReal (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : Point3 g → CoordinateFamily g), 0 < L₁ ∧
  (∀ i j, IsModerateGrowth fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : SubFamily g, CongruentMod (2 * L₁) γ.1 1 ∨ CongruentMod (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ heightSubmodule g,
      exceptionRateNNReal (sym v) y₀ • W (act5 γ v) = (ε * exceptionRateNNReal (sym (act5 γ v)) y₀) • (den γ.1 (sym v) * W v)
def AutomorphicMatrixFromInputs : Prop := ThetaAnalyticProperties → ThetaModerateGrowth → periodicity → transformLaw → nondegeneracy2 → detRelation
def ThetaConstantModularity : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ diagonal_equalizer_stable g M, ∀ τ ∈ siegelProof g, ∀ c,
  thetaConstantAtLevel M (act2 γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * thetaConstantAtLevel M τ c ^ (2 * n)
def ThetaModularityFromAux : Prop := Siegel2.SecondAuxIndex → ThetaConstantModularity
def hCubeMul : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ c₀, ∀ v ∈ heightSubmodule g, thetaConstantAtLevel M (sym v) c₀ ≠ 0 → ∃ f : archimedeanSum g → LayeredIndex g M,
  Function.Injective (fderiv ℂ (fun y p => valueRatio M c₀ (sym y) (f p)) v)
def RatioImmersionFromInputs : Prop := hLambdaBounds → ThetaModerateGrowth → hCubeMul
def ExistsLocalChart : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : Uniform2 g (Option (LayeredIndex g M)), IsStandardUniformization U c₀ T
def conjugationReduction : Prop := Siegel2.SecondAuxIndex → LocalLogApproximationAndSeparation → hLambdaBounds → ActionCocycleIdentities → hJCube → ThetaModerateGrowth → hCubeMul → ExistsLocalChart
def PeriodLieAlgebraExistence : Prop := ∀ g, ∀ τ ∈ siegelProof g, ∃ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 τ ∧ lieLocus 𝔩 τ = siegelProof g ∧ hFinMod 𝔩 τ ≤ Fintype.card (archimedeanSum g)
def PeriodLieAlgebraFromInputs : Prop := hOneLeJ → hLambdaBounds → RealSpanRationalCriterion → MultiplicityBound → FinrankComplexImageBound → PeriodLieAlgebraExistence
def hwLe : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ (b : ℕ) (u : CoordinateFamily g → ℂ) (c₀ : LayeredIndex g M) (f : archimedeanSum g → LayeredIndex g M), IsBoundedThetaForm M b u →
  isAlgebraicOver {v ∈ heightSubmodule g | thetaConstantAtLevel M (sym v) c₀ ≠ 0} (fun v p => valueRatio M c₀ (sym v) (f p)) fun v => u (sym v) / thetaConstantAtLevel M (sym v) c₀ ^ b
def ThetaFormAlgebraicityFromInputs : Prop := Siegel2.SecondAuxIndex → ConeVanishingIdealPrimeDependence → PeriodLieAlgebraExistence → hwLe
def keyEstimate : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : Point3 g → ℂ), IsModerateGrowth F →
  (∀ γ ∈ diagonal_equalizer_stable g M, ∀ v ∈ heightSubmodule g, ∀ s : ℂ, thetaConstantAtLevel M (sym (act5 γ v)) = s • thetaConstantAtLevel M (sym v) → ratIndicator M T (sym v) ≠ 0 →
    F (act5 γ v) = s ^ k * F v) → IsBoundedThetaForm M (k + 4 ^ g) fun τ => ratIndicator M T τ * F (upperTriangularCoords τ)
def ThetaFormConstructionFromInputs : Prop := Siegel2.SecondAuxIndex → hLambdaBounds → ActionCocycleIdentities → SizeBoundsUnderAction → keyEstimate
def ThetaConjugacy : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : Uniform2 g (Option (LayeredIndex g M)), IsStandardUniformization U c₀ T →
  ∀ f : archimedeanSum g → LayeredIndex g M, ∃ 𝓜, AdmissibleFunctionAlgebra U (fun p => some (f p)) 𝓜 ∧ (∀ F, IsModerateGrowth F → F ∈ 𝓜) ∧
    (fun v => (thetaConstantAtLevel M (sym v) c₀)⁻¹) ∈ 𝓜
def AdmissibleAlgebraFromInputs : Prop := Siegel2.SecondAuxIndex → hLambdaBounds → hPos13 → ThetaModerateGrowth → ModerateGrowthSubalgebra → hwLe → keyEstimate → ThetaConjugacy
def ActionDerivativeFormula : Prop := ∀ (g : ℕ) (γ : SubFamily g) (v z : Point3 g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (act5 γ) v z) * den γ.1 (sym v) = sym z
def ActionDerivativeFromInputs : Prop := hNeg → ActionCocycleIdentities → ActionDerivativeFormula
def VectorFrameExistence : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (f : archimedeanSum g → m) 𝓜, AdmissibleFunctionAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : Point3 g → CoordinateFamily g) (ι : Point3 g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (act5 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (act5 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, ComplexSubfield U 𝓜 v1 X G
def VectorFrameFromInputs : Prop := hNeg → hLambdaBounds → ActionCocycleIdentities → ActionDerivativeFormula → VectorFrameExistence
def CanonicalFormFromFrame : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Uniform2 g m) (f : archimedeanSum g → m) 𝓜, AdmissibleFunctionAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, ComplexSubfield U 𝓜 v1 X G →
    ∃ C : LocalChartModel U v1, C.f = f ∧ C.baseForm = G ∧ C.μ = 1
def CanonicalFormFromInputs : Prop := hNeg → ActionCocycleIdentities → hPos13 → CanonicalFormFromFrame
def FrameChartExistence : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → ∀ c₀, ∀ v1 ∈ heightSubmodule g, thetaConstantAtLevel M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : Uniform2 g (Option (LayeredIndex g L))) (C : LocalChartModel U v1) (f : archimedeanSum g → LayeredIndex g M), U.Ω ⊆ heightSubmodule g ∧
    ∀ v p, U.x v (C.f p) = valueRatio M c₀ (sym v) (f p)
def FrameChartFromInputs : Prop := FrobeniusGradingExists → hLambdaBounds → ActionCocycleIdentities → detRelation → ThetaConstantModularity → ExistsLocalChart → hCubeMul → ThetaConjugacy → VectorFrameExistence → CanonicalFormFromFrame → FrameChartExistence
def UniformizationFromInputs : Prop := FrobeniusGradingExists → hLambdaBounds → RealSpanLieClosure → hBetaLe5 → FrameChartExistence → analyticArcLieAlgebraBound → Siegel2.AnalyticUniformization

theorem frame_chart_and_uniformization_of_inputs (is_galois_of_algebraic_alg_closed : GaloisCompositionAndLevelFourAction) (grading_rep : FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (a7 : ConeVanishingIdealPrimeDependence) (loc : LocalLogApproximationAndSeparation) (u1 : hNeg) (hFirstCond : hOneLeJ) (hSum8 : hLambdaBounds)
    (action_identities_hold : ActionCocycleIdentities) (hStep53 : hJCube) (hMatrixInput4 : RealSpanRationalCriterion) (hMatrixAux3 : MultiplicityBound) (hDescentInput : FinrankComplexImageBound) (n0 : hPos13) (hUniformizationBound : ExpSeriesAnalyticity) (hHeightInput : ThetaAnalyticFromExpSeries) (hCommonInput : ThetaGrowthFromAnalytic)
    (hLinearVanish : RationalVanishingIdentity) (hLayerInput : GrowthSubalgebraFromAction) (hLayeredIndex : SizeBoundsFromInputs) (hWittFamily : periodicity) (hFamilyInput2 : ThetaTransformationFromInputs) (hFamilyAux9 : GradientNondegeneracyFromInputs) (hTermDOne : AutomorphicMatrixFromInputs)
    (hBoundOne2 : ThetaModularityFromAux) (base_ad_cube_mul_vec : RatioImmersionFromInputs) (rho_inv_mul_rho : conjugationReduction) (full : PeriodLieAlgebraFromInputs) (hPullData : ThetaFormAlgebraicityFromInputs) (hPullCompat : ThetaFormConstructionFromInputs) (hAdmissible42 : AdmissibleAlgebraFromInputs)
    (hGeometricInput : ActionDerivativeFromInputs) (hGeometricRealization : VectorFrameFromInputs) (hGeometricBound : CanonicalFormFromInputs) (conn : FrameChartFromInputs) : FrameChartExistence ∧ ExistsLocalChart ∧ ThetaModerateGrowth :=
  have b := hHeightInput hUniformizationBound
  have c := hCommonInput b
  have hSumBound := rho_inv_mul_rho a2 loc hSum8 action_identities_hold hStep53 c (base_ad_cube_mul_vec hSum8 c)
  ⟨conn grading_rep hSum8 action_identities_hold (hTermDOne b c hWittFamily (hFamilyInput2 is_galois_of_algebraic_alg_closed hSum8 action_identities_hold b hLinearVanish) (hFamilyAux9 b hLinearVanish)) (hBoundOne2 a2) hSumBound (base_ad_cube_mul_vec hSum8 c)
    (hAdmissible42 a2 hSum8 n0 c (hLayerInput hStep53) (hPullData a2 a7 (full hFirstCond hSum8 hMatrixInput4 hMatrixAux3 hDescentInput)) (hPullCompat a2 hSum8 action_identities_hold (hLayeredIndex hSum8 hStep53)))
    (hGeometricRealization u1 hSum8 action_identities_hold (hGeometricInput u1 action_identities_hold)) (hGeometricBound u1 action_identities_hold n0), hSumBound, c⟩
end Siegel2.AnalyticUniformization
