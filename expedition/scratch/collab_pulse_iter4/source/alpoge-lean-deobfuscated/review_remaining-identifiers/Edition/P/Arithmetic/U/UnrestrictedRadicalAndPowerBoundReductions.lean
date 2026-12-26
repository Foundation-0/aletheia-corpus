/- Reading edition
Defines radical and power bounds without parity restrictions and formulates reductions
through cubic support exclusion, weighted place counting and explicit height inequalities.
-/

import P.Arithmetic.O.OddRadicalFrameAndPowerBoundReductions
import P.Arithmetic.D.DiagonalOcticFinitenessReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples.ExplicitInequalities2
open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def UnrestrictedRadicalBound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, NondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * radicalOfValuationsBelowSeven s ^ (2 * quadraticDegreeBound ((e 3 + 3) ^ 3))
def UnrestrictedCoefficientPowerBound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → NondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * quadraticDegreeBound ((e 3 + 3) ^ 3) + 1)

def RationalQuadrupleExclusion : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), NondegenerateZeroSum u →
  ¬ GaussNorm.OctavicParametrization fun i => (u i : R)
def EighthRootLowGenusCover : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → RegularDerivationWithConstantKernel D → (∀ i, u i ≠ 0) → u 0 = 1 →
  AtNormalizedPlaces K u (fun _ e => 8 ∣ e) → IsGeometricValuation K v → (∃ t, secondaryOrder (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ genus2 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ points2 K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def CubicSupportExclusion : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → ChartModel Ψ a b d L x y → Squarefree p → p.natDegree = 3 → QuadraticPolynomialModel p t z →
  ¬ NormalizedOrdersIn (fourLinearForms c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def UnrestrictedPlaceCount : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  SingularRootsCondition n Ψ c f → ChartModel Ψ a b d L x y → PlaceCountInequality Ψ c f x y

def CubicSupportExclusionReduction : Prop := padicApproximateLogExists → NormalizedWeierstrassModelTransfer → DerivationFlowFromSmoothCubic → UnitDiscriminantAtlasWithChartData → LargeParameterAtlasWithChartData → DyadicComplexFromVanishingAtlas → OddRadicalCubicSupportExclusion → OrderSumRestrictionOfUnitGap → EighthRootLowGenusCover →
  LowGenusModelExistence → GaussNorm.TwoAdicDerivationAndComplexExistence → OcticBounds.OcticMinorNonvanishingAndPlaceRegularity → OcticBounds.RationalFieldDerivationExists → GaussNorm.PairingCriterionOfMatchedBasic → RationalQuadrupleExclusion → CubicSupportExclusion
def UnrestrictedPlaceCountReduction : Prop := CharZeroFourPolynomialDegreeBound → LowGenusModelExistence → CubicSupportExclusion → UnrestrictedPlaceCount
def RadicalAndPowerBoundReduction : Prop := ∀ e K G ρ, HomogeneousRelationOrBound e K → BinaryFormRadicalBound ρ → BoundedNumberFieldZero G → FrameExistence3 → ExistsSmallCoverPolynomial → ChartModelExists →
  UnrestrictedPlaceCount → GrowthParametersOfFewOptimal → BoundedGrowthParameterDescent → FrameCountHeightInequality → FrameHeightBounds → UnrestrictedRadicalBound e K G ρ ∧ UnrestrictedCoefficientPowerBound e K G ρ

end ArithmeticCore.DiophantineExamples.ExplicitInequalities2
