/- Reading edition
States the core hypotheses of the local approximation framework, including weight bounds,
local charts at involutions, algebraicity of bounded rational matrices, spreading
idempotents, Gram volume gains and transport under automorphisms.
-/

import P.PureShimura.L.LocalPatchGluingOfForms
import P.PureShimura.C.ConjugatedProjectionRankBound
import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet
open Matrix Complex MeasureTheory Metric PureShimura2 PureShimura2.SubdataAndModularForms
open W (norm2 realSquareMatrix reindexRat IsReduced2 IsTrivialOn FrameworkConditions isLieEmbeddingWithBasepoint isIrreducibleDatum AdmissibleExtension ExponentVector boundedIntegralGeneratorData domainComplexDimension)
open EntrywiseAnalyticAt (blockMinGram)
open ModularFunctionBounds (Lift)

def X (k : ℕ) (R : ℝ) : ℝ := Real.exp^[k] R
def hDivMul2 (c : ℕ) (D : Datum2) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
  1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c ∧ (∀ v, hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ c * hPolar D y v) ∧
  (∀ T : ℝ, (∀ v, hPolar D x v ≤ T * hPolar D y v) → 0 ≤ T → domainSeparation D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (domainSeparation D y x) ∧ hPolar D y y ≤ c ∧
  ∀ v w, hPolar D y (ad D.L ℝ v *ᵥ w) ≤ hPolar D y v * hPolar D y w ∧ (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w) ^ 2 ≤ hPolar D y v * hPolar D y w
def LocalStatement (c : ℕ) (D : Datum2) : Prop := ∀ t y, IsAdmissible14 D t y → ∃ d ≤ domainComplexDimension D, (t = 1 → d = domainComplexDimension D) ∧ ∃ β χ, LocalAlgebraicChart c D t y (d := d) β χ
theorem specialization_eq : NumericalBounds = forAllBoundedDimensions hDivMul2 := rfl
theorem localCharts_eq_forAllBoundedDimensions : RankStatement = forAllBoundedDimensions LocalStatement := rfl
def SourceSlot (R n : ℕ) : Prop := 8192 ≤ R ∧ n ≤ R ∧ ∃ c ≤ R, ∃ c' ≤ R, 0 < c ∧ ∀ D : Datum2, D.n ≤ n → hDivMul2 c D ∧ LocalStatement c' D
def DimensionBoundOfQuadraticLowerBound : Prop := ∀ n R, 8192 * (n + 1) ^ 2 ≤ R → SourceSlot R n
def LocalIntegrality2 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
def QuadraticFormOperatorBound {n : ℕ} (Q A : SquareMatrix n ℝ) (r : ℝ) : Prop := ∀ v, (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v ≤ r ^ 2 * (v ⬝ᵥ Q *ᵥ v)
def EffectiveBoundStatement : Prop := ∀ n (Q : SquareMatrix n ℝ) (K : Set (SquareMatrix n ℝ)) (ρ ε : ℝ) (v : SquareMatrix n ℝ → ℂ), Q.PosDef → IsPreconnected K → (∀ p ∈ K, QuadraticFormOperatorBound Q p 1) →
  0 < ρ → ρ ≤ 1 → (∀ p ∈ K, ∀ q ∈ K, QuadraticFormOperatorBound Q (p - q) ρ → ‖v p - v q‖ ≤ ε) → ∀ p ∈ K, ∀ q ∈ K, ‖v p - v q‖ ≤ (4 * (n + 1) / ρ) ^ (n ^ 2 + 1) * ε
def TwistedTorsionFiberOfHeightBounds : Prop := ∀ (D : Datum2) ν (R : ℕ), isInvariantGroupMeasure D ν → SourceSlot R D.n → ∀ k : ℕ, X 2 R ≤ k →
  let w := fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ X 2 R * ∫ g, w g ∂ν ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    ∫ g in {g | ρ ≤ k * domainSeparation D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ X 2 R / ρ * ∫ g, w g ∂ν
def HasBoundedAnnihilator {n : ℕ} {K : Type} [CommRing K] (R : ℕ) (T : SquareMatrix n K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval T P = 0
def ZeroEstimates : Prop := ∀ (D : Datum2) y (t : Fin 2 → SquareMatrix D.n ℝ) (η : ℝ) (R c : ℕ), SourceSlot R D.n → (∀ i, IsAdmissible14 D (t i) y) →
  (∀ v ∈ D.pp y, (∀ i, t i *ᵥ v = -v) → v = 0) → HasBoundedAnnihilator R (1 + t 0 + (1 + t 1)) → 1 ≤ R * η → X 6 R ≤ c → ModularFunctionBounds.Std.archimedeanSum c η D y t
def ConditionalTransferStatement : Prop := EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → FunctionalTranscendence.PeriodCoordinateTopology → HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → liftStatement → LocalIntegrality2 → EffectiveBoundStatement → TwistedTorsionFiberOfHeightBounds → ZeroEstimates
def BoundedRationalMatrixIsAlgebraic : Prop := ∀ n R (T : SquareMatrix n ℚ), ScaleAtLeast65536 R → n ≤ R → (∀ i j, (T i j).den ≤ R ∧ |(T i j).num| ≤ R) → HasBoundedAnnihilator (A 1 R) T
def BoundedAnnihilatorTransfer : Prop := ∀ D₀ D ι N Y R (s : SquareMatrix _ ℚ) (T : SquareMatrix _ ℚ), AdmissibleExtension D₀ D ι N Y → T * ι = ι * s → (∀ ω ∈ boundedIntegralGeneratorData D, ω * T = T * ω) → HasBoundedAnnihilator R s →
  HasBoundedAnnihilator R (realSquareMatrix T)

section
variable (b : ℝ) (D : Datum2) (y : Vec2 D.n ℝ) (t P : SquareMatrix D.n ℝ)
def scaledIdealSubmodule : Prop := ∀ W : Submodule ℝ (Vec2 D.n ℝ), W ≠ ⊥ → (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0) →
  ∃ v ∈ D.pp y, t *ᵥ v = v ∧ hPolar D y v ≤ 1 ∧ ∃ x ∈ W, hPolar D y x ≤ 1 ∧ ∀ z ∈ W, 1 ≤ b * hPolar D y (ad D.L ℝ v *ᵥ x - z)
def IsAdStable : Prop := P ≠ 0 ∧ P * P = P ∧ ∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P
end
def BoxRow (R : ℕ) (D : Datum2) : Prop := D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R
def AvoidsKernels (F : ℕ → ℕ) : Prop := ∀ (D : Datum2) y t P R, ScaleAtLeast65536 R → BoxRow R D → hasBoundedCoords ℝ R y → hasBoundedCoords ℝ R t → y ∈ D.X → IsAdStable D P →
  (∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) →
    W = ⊥) → ∃ P', IsAdStable D P' ∧ scaledIdealSubmodule (F R) D y t P'
def BoundedWitnessTransfer : Prop := ∀ D₀ D ι N Y b y (s : SquareMatrix _ ℚ) (t : SquareMatrix _ ℚ) P, isIrreducibleDatum D₀ → isIrreducibleDatum D → AdmissibleExtension D₀ D ι N Y → y ∈ D₀.X → t * ι = ι * s →
  (∀ ω ∈ boundedIntegralGeneratorData D₀, ω * s = s * ω) → (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) → IsAdStable D₀ P → scaledIdealSubmodule b D₀ y (realSquareMatrix s) P →
    ∃ P', IsAdStable D P' ∧ scaledIdealSubmodule b D (reindexRat ι y) (realSquareMatrix t) P'
def GramVolumeGainInequality : Prop := ∀ n j (Q S : SquareMatrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) (T δ : ℝ) (u : Vec2 j ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  0 < T → (T • Q - Q * S).PosSemidef → (B *ᵥ u) ⬝ᵥ Q *ᵥ B *ᵥ u ≤ 1 → 0 ≤ δ →
  (∀ z, T ^ 2 * δ ≤ (S *ᵥ B *ᵥ u - B *ᵥ z) ⬝ᵥ Q *ᵥ (S *ᵥ B *ᵥ u - B *ᵥ z)) → (1 + δ) * hRelation3 Q B ^ 2 ≤ hRelation3 (Q * S) B * hRelation3 (Q * S⁻¹) B
def isotropicDecay : Prop := ∀ (D : Datum2) (t P : SquareMatrix D.n ℝ) (R c : ℕ) d β χ, SourceSlot R D.n → IsAdmissible14 D t D.y₀ → IsAdStable D P → scaledIdealSubmodule R D D.y₀ t P → c ≤ R → d ≤ R →
  LocalAlgebraicChart c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 1 ≤ X 2 R * s ∧ s ≤ 1 ∧ 1 ≤ X 2 R * η ∧ η ≤ 1 ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * killingMatrix2 D.L ℝ * B = 0 → (∃ A : SquareMatrix j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, hRelation3 (D.twistedKillingForm (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * hRelation3 (D.twistedKillingForm D.y₀) B ^ (-s : ℝ)
def contractionFromAdmissibility : Prop := AdmissibilityAlongDisc → GramVolumeGainInequality → isotropicDecay
def ReducedBasisWithStableMinima (c : ℝ) (n : ℕ) : Prop := 1 ≤ c ∧ ∀ Q : SquareMatrix n ℝ, Q.PosDef → ∃ (P : IntGL n) (χ : Fin n → ℝ), Monotone χ ∧
  Siegel2.LaurentPoly c⁻¹ ((Siegel2.intMatrixToReal2 P.1)ᵀ * Q * Siegel2.intMatrixToReal2 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * successiveMinimum Q j ∧
    successiveMinimum Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : SquareMatrix n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → successiveMinimum Q' j ≤ T ^ j * successiveMinimum Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        successiveMinimum Q' j = hRelation3 Q' ((Siegel2.intMatrixToReal2 P.1).submatrix id (Fin.castLE h)))
def ConsistentWithZero (c : ℕ) (D : Datum2) (Y : ℕ) : Prop := IsField (Algebra.adjoin ℚ (boundedIntegralGeneratorData D)) ∧ ∃ S : Set (SquareMatrix D.n ℤ),
  (Submodule.span ℚ (Transfer4.queryKey '' S) : Set (SquareMatrix D.n ℚ)) = boundedIntegralGeneratorData D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    hPolar D y (ω.map Int.cast *ᵥ v) ≤ (Y + 2) ^ c * hPolar D y v
theorem reductionTheory_eq_forAll : HeightFiniteness = ∀ n, ∃ c, ReducedBasisWithStableMinima c n := rfl
theorem boundedGenerators_eq_forAll : boundedUnitGenerators = forAllPeriodPoints ConsistentWithZero := rfl
def IsGenericPair : Prop := ∀ (D : Datum2) y (l P : SquareMatrix D.n ℝ) (R c c' Y Z k : ℕ) (m : ℝ) f, SourceSlot R D.n → m ≤ R → ReducedBasisWithStableMinima m D.n → c' ≤ R → ConsistentWithZero c' D Y →
  isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ Y → IsAdmissible14 D l y → IsAdStable D P → scaledIdealSubmodule R D y l P → X 4 R ≤ c → 0 < k → D.IsHolomorphicAtIdentity f →
  (∀ x ∈ IsTrivialOn D l, norm2 D k f x ≤ 1) → ∀ x ∈ IsTrivialOn D l, IsReduced2 D Z x →
    ∃ x' ∈ IsTrivialOn D l, IsReduced2 D ((Y + 2) ^ c) x' ∧ norm2 D k f x ≤ (Y + Z + 2) ^ (c * k) * norm2 D k f x'
def genericPairAssembly : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → HeightFiniteness → isotropicDecay → IsGenericPair
def SpreadTransportUnderAutomorphism : Prop := ∀ (D : Datum2) b y t l P α, N.isAutomorphismMatrix D α → l * α = α * t → IsAdStable D P → scaledIdealSubmodule b D y t P →
  IsAdStable D (α * P * α⁻¹) ∧ scaledIdealSubmodule b D (α *ᵥ y) l (α * P * α⁻¹)
def PositiveNormalMemFramework : Prop := ∀ (D : Datum2) y (g g' : SquareMatrix D.n ℝ), y ∈ D.X → N.isAutomorphismMatrix D g → gᵀ * D.twistedKillingForm y = D.twistedKillingForm y * g' → g * g' = g' * g →
  (∀ v, v ≠ 0 → 0 < v ⬝ᵥ D.twistedKillingForm y *ᵥ g *ᵥ v) → g ∈ FrameworkConditions D
def LocalImmersionStatement (F : ℕ → ℕ) : Prop := ∀ (D : Datum2) m (ρ : Fin D.n → SquareMatrix m ℚ) ψ a y z t e R, ScaleAtLeast65536 R → BoxRow R D → m ≤ R → hasBoundedCoords ℝ R y →
  hasBoundedCoords ℝ R (fun i => realSquareMatrix (ρ i), realSquareMatrix ψ, realSquareMatrix a, fun i => realSquareMatrix (t i), fun i => realSquareMatrix (e i)) → GaussianFiltrationData ρ ψ a y z t e →
  ∃ p ∈ Algebra.adjoin ℝ {realSquareMatrix a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → _) (A : Fin 2 → SquareMatrix m ℝ), (∀ i, g i ∈ FrameworkConditions D ∧
    Lift ρ ψ a (g i) (A i) ∧ ∀ u, F R * hPolar D y ((g i * realSquareMatrix (t i) * (g i)⁻¹ - realSquareMatrix (t i)) *ᵥ u) ≤ hPolar D y u) →
    (A 0 * realSquareMatrix (e 0) * (A 0)⁻¹ * p).rank ≤ (A 1 * realSquareMatrix (e 1) * (A 1)⁻¹ * (A 0 * realSquareMatrix (e 0) * (A 0)⁻¹ * p)).rank + 2

end PureShimuraBounds2.TorusRealizesGoodSet
