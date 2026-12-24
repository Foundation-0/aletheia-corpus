/- Reading edition
Defines propositions for counting rational points on curves of genus at least two over
number fields, covering unapproximated points, height reduction, fibre counts of places,
and a uniform Northcott bound.
-/

module
public import P.Consequences.C.CurvePointCountingCorollaries
public import P.Arithmetic.R.RationalPlaceCountReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Module Polynomial ArithmeticResults.Curves2

def PlaneModelExists : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g → ∃ (G : F[X][X]) (t y : K), ArithmeticResults.Curves2.importedIsModel G t y ∧ DegreeLe2 G n

def CurveFieldIsOneVar : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K → IsOneVarFunctionField F K

def UnapproximatedPointsBound (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g → ∀ (G : F[X][X]) (t y : K), ArithmeticResults.Curves2.importedIsModel G t y → DegreeLe2 G n →
      {O ∈ points2 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        StatementData.ht a ≤ A * (height2 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def HeightReductionFromManyPoints (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g → ∀ (G : F[X][X]) (t y : K), ArithmeticResults.Curves2.importedIsModel G t y → DegreeLe2 G n →
      ∀ J : ℝ, height2 G ≤ J →
        (N : ℕ∞) < {O ∈ points2 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          StatementData.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), ArithmeticResults.Curves2.importedIsModel G' t' y' ∧ DegreeLe2 G' n₀ ∧
          height2 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def FibrePlaceCountBound : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ points2 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def FibrePlaceCountReduction : Prop := CurveFieldIsOneVar → NearPlaceCountBound → FibrePlaceCountBound

def NorthcottUniformBound : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | StatementData.ht a ≤ B}.encard ≤ k

def NorthcottUniformFromFinite : Prop := ArithmeticCore.UniformDegreeBound2.BoundedHeightFiniteness2 → NorthcottUniformBound

def FinalAssembly3 : Prop := PlaneModelExists → FibrePlaceCountBound → NorthcottUniformBound → (∀ d : ℕ, UnapproximatedPointsBound {d}) →
  (∀ d : ℕ, HeightReductionFromManyPoints {d}) → UniformPlaceCountBound

def SmallHeightModelReduction : Prop := PlaneModelExists → UnapproximatedPointsBound Set.univ → HeightReductionFromManyPoints Set.univ → SmallHeightModelExists

end ArithmeticCore.HankelDeterminantsAndCurves
