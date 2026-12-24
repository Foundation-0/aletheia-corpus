/- Reading edition
States degree bounds for plane models, monotonicity of small models, counts of rational
places near or far from small height values, and assembles these into rational place and
small model bounds.
-/

module
public import P.Arithmetic.P.PlaneModelsAndRationalPlaceCounts
public import P.Arithmetic.N.NearPlaceCountViaApproximation
public import P.Arithmetic.H.HeightAndFinitenessInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Height Module

def HasUniformPlaneModelsByGenus : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IsOneVarFunctionField F K → genus2 F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), importedIsModel F K n t y c

def DegreeBoundOfPlaneModel : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), importedIsModel F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def SmallModelMono : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → HasSmallHeightModel F K n h → HasSmallHeightModel F K n' h

def FarPlacesFew (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsOneVarFunctionField F K → genus2 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), importedIsModel F K n t y c →
      {O ∈ positive_genus_bound_after_three_jumps F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def ManyNearPlacesSmallModel (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsOneVarFunctionField F K → genus2 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), importedIsModel F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ positive_genus_bound_after_three_jumps F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        HasSmallHeightModel F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def NearPlaceCountBound : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsOneVarFunctionField F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ positive_genus_bound_after_three_jumps F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def NearPlaceCountOfSingle : Prop := NearPlaceCountSingle → NearPlaceCountBound

def RationalPlaceBoundAssembly : Prop := HasUniformPlaneModelsByGenus → DegreeBoundOfPlaneModel → SmallModelMono → NearPlaceCountBound → ArithmeticCore.UniformDegreeBound2.BoundedHeightFiniteness2 →
  (∀ d : ℕ, FarPlacesFew {d}) → (∀ d : ℕ, ManyNearPlacesSmallModel {d}) → UniformPointBoundPerField

def SmallModelAssembly : Prop := HasUniformPlaneModelsByGenus → SmallModelMono → FarPlacesFew Set.univ → ManyNearPlacesSmallModel Set.univ → ManyPointsSmallModel

end ArithmeticCore.HankelDeterminantsAndCurves
