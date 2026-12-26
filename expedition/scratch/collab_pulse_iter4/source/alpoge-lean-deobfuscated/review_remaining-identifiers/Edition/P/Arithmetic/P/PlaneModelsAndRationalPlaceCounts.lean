/- Reading edition
Defines plane models of function fields by a transcendental generator and a bivariate
relation, small height models over number fields, and the uniform bounds on rational
places of curves of genus at least two.
-/

module
public import P.Arithmetic.F.FunctionFieldGenusAndPlaces
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open NumberField Height Module

def importedIsModel (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def HasSmallHeightModel (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), importedIsModel F K n t y c ∧ logHeight c ≤ h

def UniformPointBoundPerField : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsOneVarFunctionField F K → genus2 F K = g → (positive_genus_bound_after_three_jumps F K).encard ≤ B

def ManyPointsSmallModel : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IsOneVarFunctionField F K → genus2 F K = g →
    (N : ℕ∞) < (positive_genus_bound_after_three_jumps F K).encard → HasSmallHeightModel F K n (C * (1 + Real.log |(discr F : ℝ)|))

def UniformDegreeBound2 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IsOneVarFunctionField F K → genus2 F K = g →
    (positive_genus_bound_after_three_jumps F K).encard ≤ B

def LogDiscriminantBound (𝒟 : Set ℕ) : Prop := ArithmeticCore.V.LogJacobianHeightBound3 𝒟 fun C L => C * (1 + L)

def AbcCriteria : Prop := ∀ d : ℕ, ArithmeticCore.V.LogJacobianHeightBound3 {d} fun C L => L + C

end ArithmeticCore.HankelDeterminantsAndCurves
