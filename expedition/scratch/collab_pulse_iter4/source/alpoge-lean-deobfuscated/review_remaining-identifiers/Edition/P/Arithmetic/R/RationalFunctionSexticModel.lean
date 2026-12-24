/- Reading edition
Constructs a rational function field model with coordinates 1 and X, a homogeneous sextic
equation of level two and coefficients with denominator X⁶ − 1.
-/

import P.Arithmetic.A.AuxiliaryParameterEstimateAssemblyPart5

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ImportedLogarithmicSpecialAck

namespace ArithmeticCore.DiagonalCubicParameters.SexticParameterModel

scoped instance (priority := high) ratFuncAlgebra : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def sexticDenominator : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem sextic_denominator_ne_zero : sexticDenominator ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [sexticDenominator] using h

def joinedRays : ImportedModel ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  coordinatesGenerateField := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def homogeneousSextic : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem aeval_homogeneous_sextic : aeval joinedRays.x homogeneousSextic = sexticDenominator := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def sexticDivisorData : WeightedEquationSystem joinedRays where
  count := 1
  size := 1
  eqn _ _ := homogeneousSextic
  deg _ := 6
  level := 2
  weight _ := 1
  levelPos := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [aeval_homogeneous_sextic]; exact sextic_denominator_ne_zero⟩

def base_proof : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / sexticDenominator

end ArithmeticCore.DiagonalCubicParameters.SexticParameterModel
