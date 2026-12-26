/- Reading edition
Defines polarized variation data, chart compatibility, and the key propositional
statements on commutator spans, frame charts, Wronskian expansions and uniform bounds,
together with the implications linking them.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
import P.PureShimura.A.AutomorphicFormGrowthInputs
import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.MixedShimura.A.AnalyticUniformizationFramework
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

structure PolarizedVariationData (g : ActionDatum) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : SubFamily g →* Matrix p p ℤ
  K : Point3 g → Matrix p p ℝ
  H : Point3 g → Matrix p p ℝ
  hAnalytic2 : matrixAnalyticOn ℝ K g.X ∧ matrixAnalyticOn ℝ H g.X
  pos : ∀ v ∈ g.X, (H v).PosDef ∧ ∀ w, hNoPrimeFactor ℝ H v w = H v * hNoPrimeFactor ℝ K v (I • w)
  inv : ∀ γ, ∀ v ∈ g.X, (frameZeroSet (ρ γ))ᵀ * H (act5 γ v) * frameZeroSet (ρ γ) = H v
  tagCoordMap : ∀ β, AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf g.X → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ upperHalf, ∀ i j,
    |H (β u) i j| ≤ C * ackermannBound2 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * ackermannBound2 u ^ c
structure ThetaCoordinateChange (D : Datum2) where
  N : ℕ
  B : Matrix (Fin D.n) (Fin N) ℂ
  Ω : Set (Fin N → ℂ)
  pt : (Fin N → ℂ) → Vec2 D.n ℝ
  cd : Vec2 D.n ℝ → Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Function.Injective B.mulVec ∧ D.pm D.y₀ * B = B
  bij : (∀ v ∈ Ω, pt v ∈ D.X ∧ cd (pt v) = v) ∧ ∀ y ∈ D.X, cd y ∈ Ω ∧ pt (cd y) = y ∧ B *ᵥ cd y = D.co D.y₀ y
  hAnalytic2 : AnalyticOnNhd ℝ pt Ω ∧ ContinuousOn cd D.X
  cr : ∀ v ∈ Ω, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w)
  holomorphic : ∀ γ, IsAut2 D.L D.y₀ γ → AnalyticOnNhd ℂ (fun v => cd (act2 γ (pt v))) Ω
def IsCompatibleChartData {D : Datum2} (c : ThetaCoordinateChange D) (M : ℕ) (a : D.level2 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (ρ : D.level2 M →* SquareMatrix D.n ℤ)
    (WeightControlled AdmissibleSubspaceSequence : SquareMatrix D.n (MvPolynomial (Fin c.N) ℂ)) : Prop := (∀ γ v, a γ v = c.cd (act2 γ.1 (c.pt v)) ∧ ρ γ = γ.1.1) ∧
  ∀ v, WeightControlled.map (MvPolynomial.eval v) = D.e2 (c.B *ᵥ v) ∧ AdmissibleSubspaceSequence.map (MvPolynomial.eval v) = D.e2 (-(c.B *ᵥ v))
def ForAllGaloisExtensions (P : ∀ (D : Datum2) (M : ℕ) (g : ActionDatum), (Point3 g → Vec2 D.n ℝ) → (SubFamily g → D.level2 M) → (SquareMatrix D.n ℂ → MatrixFamily g ℂ) → Prop) : Prop :=
  ∀ (D : Datum2) (c : ThetaCoordinateChange D) (M : ℕ) a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂, IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence →
    P D M ⟨Fin c.N, Fin D.n, D.level2 M, c.Ω, a, ρ, WeightControlled, AdmissibleSubspaceSequence, D.bracket2 D.y₀, c.op.1, h₁, h₂⟩ c.pt id id
structure WittMultiIndex (D : Datum2) (B : Set (Vec2 D.n ℝ)) (Γ : Set (IntGL D.n)) (U : RationalSubspace D.n) : Prop where
  hConv2 : ∀ y ∈ B, D.IsMinimalLie U y ∧ B ⊆ D.subspaceSlice U y
  span : ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntGL D.n), (∀ i, γ i ∈ Γ) ∧ ∀ b : SquareMatrix D.n ℚ,
    ad D.L ℚ x * b - b * ad D.L ℚ x = ∑ i, c i • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b)

def PeriodCoordinateTopology : Prop := ∀ D : Datum2, ∃ c : ThetaCoordinateChange D, ∀ M, ∃ a ρ WeightControlled AdmissibleSubspaceSequence, IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
  AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ AdmissibleSubspaceSequence * WeightControlled = 1 ∧ D.bracket2 D.y₀ * D.bracket2 D.y₀ = D.bracket2 D.y₀
def PeriodTopologyImplication : Prop := hNeg → Lie.Comparison2 → Lie.PeriodDomainCompatibility → PeriodCoordinateTopology
def KeyVanishingStatement : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) Γ,
  IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : PolarizedVariationData g p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ ∈ Γ, ∀ b ∈ Λ, R.ρ γ *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ, (R.K q.2.1 - R.K q'.2.1) *ᵥ (fun i => (b i : ℝ)) ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def ChainReduction : Prop := hNeg → AdjointPairs → IntegralLatticeBasisExists → SubharmonicConstancy2 → mainStatement → KeyVanishingStatement
def CommutatorSpanStatement : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) Γ,
  IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (p : Type) [Fintype p] [DecidableEq p] (R : PolarizedVariationData g p), ∀ q ∈ S, ∀ q' ∈ S,
    ∃ (s : Finset (SubFamily g)) (c : SubFamily g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ s, c γ • (frameZeroSet (R.ρ γ) * b * frameZeroSet (R.ρ γ⁻¹) - b)
def CommutatorSpanFromKey : Prop := hNeg → MatrixInvDetDerivative → KeyVanishingStatement → CommutatorSpanStatement
def ChartVariationExists : Prop := ForAllGaloisExtensions fun D _ g pt π _ => ∃ R : PolarizedVariationData g (Fin D.n), (∀ γ, R.ρ γ = (π γ).1.1) ∧ ∀ v, R.K v = (2 : ℝ) • ad D.L ℝ (pt v)
def ChartVariationFromInputs : Prop := EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs → ChartVariationExists
def CanonicalHeightBoundForInducedHom : Prop := ForAllGaloisExtensions fun D _ g pt π _ => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) Γ, IsEquivariantSheetCover h S Γ → IsConnected S → ∃ U, WittMultiIndex D ((fun p => pt p.2.1) '' S) ((fun γ => (π γ).1) '' Γ) U
def AdmissibleSpanFromInputs : Prop := mainStatement → CommutatorSpanStatement → ChartVariationExists → CanonicalHeightBoundForInducedHom
def uniformFromCore : Prop := ForAllGaloisExtensions fun D _ g pt π ι => ∀ B (Γ : Subgroup (SubFamily g)) U 𝔥 (E : Submodule ℂ (MatrixFamily g ℂ)), ∀ v ∈ g.X, pt v ∈ B →
  WittMultiIndex D B ((fun γ => (π γ).1) '' Γ) U → isLieSubalgebra 𝔥 → (∀ γ ∈ Γ, isInertConjugate 𝔥 (conjAction3 ℂ γ)) → (∀ b ∈ 𝔥, ev v b ∈ E) → ι 1 = 1 →
    D.hFinMod U (pt v) ≤ Module.finrank ℂ E
def AdmissibilityAlongDisc : Prop := ∀ (D : Datum2) U y t₀, D.LocalModelGrowth y → t₀ ∈ ball (0 : ℂ) 1 → D.TorsionMatrixCompatibility U (y t₀) → (∀ᶠ t in 𝓝 t₀, y t ∈ D.subspaceSlice U (y t₀)) →
  D.TorsionMatrixCompatibility U (y 0) ∧ D.hFinMod U (y 0) = D.hFinMod U (y t₀) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.subspaceSlice U (y 0)
def DefiningMatrixHeightBound : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D), ∃ 𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ (fun y => F (c.cd y)) ∈ D.polynomialGrowthFunctions) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
    ∀ f, D.IsHolomorphicAtIdentity f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω
def DifferentialSubalgebraFromInputs : Prop := AnalyticityAndNormalSums → Lie.Comparison2 → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → DefiningMatrixHeightBound
def BoundedWronskianPowerExpansion : Prop := ∀ (D : Datum2) (c : ThetaCoordinateChange D) (M k : ℕ) (f : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm M k (f i)) →
  D.IsAutomorphicForm M ((c.N + 1) * k + 1) fun y => (Matrix.of fun i => Fin.cons (f i y) fun p =>
    fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def WronskianExpansionFromInputs : Prop := N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → N.AdaptedValuationEstimates → F.CanonicalHeights2 → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → DefiningMatrixHeightBound → BoundedWronskianPowerExpansion
def UniformBounds2 : Prop := ForAllGaloisExtensions fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ T ∈ 𝒯, ∀ 𝒰, T ⊆ 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : Uniform2 g (Option κ), U.Γ = ⊤ ∧ U.Ω = g.X ∩ pt ⁻¹' nonvanishingLocus D.X θ 𝒰 ∧
    (U.x = fun v => ratioCoords2 θ c₀ 𝒰 (pt v)) ∧ SeparatedByPoints U ∧ IsPreconnected U.Ω ∧ (U.Ω.Nonempty → ∃ P, IsDefiningPrime U P) ∧
    ∀ v ∈ U.Ω, ∃ f : archimedeanSum g → κ, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v)
def UniformBoundsFromInputs : Prop := NonvanishingLocusConnected → ThetaRatioClosureStatement → DefiningMatrixHeightBound → UniformBounds2
def SliceSubvarietyAndDimension : Prop := ∀ (g : ActionDatum) (m : Type) [Fintype m] (U : Uniform2 g m) P (f : archimedeanSum g → m), IsDefiningPrime U P →
  ∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
def SubvarietyDimensionFromInputs : Prop := ConnectedPrimeLocusLift → TranscendenceStatement → SliceSubvarietyAndDimension
def FrameChartExistence : Prop := ForAllGaloisExtensions fun D M g pt _ _ => ∀ (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯 (U : Uniform2 g (Option κ)) P c₀
  (f : archimedeanSum g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 → IsDefiningPrime U P →
    (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = Siegel2.F.embed2 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : LocalChartModel U v1, C.f = fun p => some (f p)
def FrameChartFromInputs : Prop := hNeg → MatrixInvDetDerivative → hPos13 → N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → EntrywiseAnalyticAt.existsEquivariantMatrixForm → DefiningMatrixHeightBound → BoundedWronskianPowerExpansion → SliceSubvarietyAndDimension → FrameChartExistence
def UniformizationFromInputs : Prop := PeriodCoordinateTopology → NormalizedEvaluationBound → ImplicitDataFromFrame → SectionDataFromImplicit → uniformLevelBound → CanonicalHeightBoundForInducedHom → uniformFromCore → AdmissibilityAlongDisc → UniformBounds2 → FrameChartExistence → AnalyticUniformization
def FinalBranchFromInputs : Prop := PeriodCoordinateTopology → DefiningMatrixHeightBound → ThetaRatioClosureStatement → ZeroProductOnConnectedCover → ConnectedPrimeLocusLift → CanonicalHeightBoundForInducedHom → UniformBounds2 → PrimeFiltrationFamily
def ClosedCriterionImplication : Prop := F.CanonicalHeights2 → EntrywiseAnalyticAt.HasPermutationExpansion → CharacterizationStatement

end PureShimura2.FunctionalTranscendence
