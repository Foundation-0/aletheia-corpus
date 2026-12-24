/- Reading edition
Defines chartwise model height improvement and exceptional point bounds, then formulates
reductions from generic curve models to prime charts and global bounds.
-/

module
public import P.Arithmetic.G.GenericPlaneModelCoefficientCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Module Polynomial ArithmeticResults.Curves2

def ModelHeightImprovementOnChart (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (CoefficientRing n)) (f : CoefficientRing n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g →
      ∀ (G : F[X][X]) (t y : K), importedIsModel G t y → DegreeLe2 G n → InCoefficientChart I f (coeffGrid n G) →
        ∀ J : ℝ, height2 G ≤ J →
          (N : ℕ∞) < {O ∈ points2 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            StatementData.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), importedIsModel G' t' y' ∧ DegreeLe2 G' n₀ ∧
            height2 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def ExceptionalPointBoundOnChart (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (CoefficientRing n)) (f : CoefficientRing n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g →
      ∀ (G : F[X][X]) (t y : K), importedIsModel G t y → DegreeLe2 G n → InCoefficientChart I f (coeffGrid n G) →
        {O ∈ points2 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          StatementData.ht a ≤ A * (height2 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def GlobalHeightImprovementFromCharts : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (CoefficientRing n), ℘.IsPrime → ∃ f ∉ ℘, ModelHeightImprovementOnChart 𝒟 g n₀ n A η ℘ f) → ModelHeightImprovementOnChart 𝒟 g n₀ n A η ⊥ 1

def GlobalPointBoundFromCharts : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (CoefficientRing n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ExceptionalPointBoundOnChart 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ExceptionalPointBoundOnChart 𝒟 g n N A ⊥ 1

def PrimeChartHeightImprovement (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (CoefficientRing n), ℘.IsPrime → ∃ f ∉ ℘, ModelHeightImprovementOnChart 𝒟 g n₀ n A η ℘ f

def PrimeChartExceptionalPointBound (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (CoefficientRing n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ExceptionalPointBoundOnChart 𝒟 g n N A ℘ f

def GenericModelDichotomy : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    IsCurveFunctionField F K → ArithmeticResults.Curves2.genus2 F K = g → importedIsModel G t y → DegreeLe2 G n → ¬ InCoefficientChart ℘ f (coeffGrid n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (residueFractionField ℘) K) (t y : K), IsCurveFunctionField (residueFractionField ℘) K ∧
    ArithmeticResults.Curves2.genus2 (residueFractionField ℘) K = g ∧ importedIsModel (genericModelPolynomial ℘) t y

def GenericModelHeightImprovement (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (residueFractionField ℘) K] (t y : K),
    IsCurveFunctionField (residueFractionField ℘) K → ArithmeticResults.Curves2.genus2 (residueFractionField ℘) K = g → importedIsModel (genericModelPolynomial ℘) t y →
      ∃ f ∉ ℘, ModelHeightImprovementOnChart 𝒟 g n₀ n A η ℘ f

def GenericModelExceptionalPointBound (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (residueFractionField ℘) K] (t y : K),
    IsCurveFunctionField (residueFractionField ℘) K → ArithmeticResults.Curves2.genus2 (residueFractionField ℘) K = g → importedIsModel (genericModelPolynomial ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ExceptionalPointBoundOnChart 𝒟 g n N A ℘ f

def GenericToPrimeChartHeightImprovement : Prop := ∀ 𝒟 : Set ℕ, GenericModelDichotomy → GenericModelHeightImprovement 𝒟 → PrimeChartHeightImprovement 𝒟

def GenericToPrimeChartPointBound : Prop := ∀ 𝒟 : Set ℕ, GenericModelDichotomy → GenericModelExceptionalPointBound 𝒟 → PrimeChartExceptionalPointBound 𝒟

end ArithmeticCore.HankelDeterminantsAndCurves
