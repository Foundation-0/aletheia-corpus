/- Reading edition
Identifies an alternative theta family with level theta functions and uses this
identification to discharge the addition formula, polynomial transfer and coefficient
bound statements from earlier results.
-/

import P.MixedShimura.U.UltraproductDerivationStatements
import P.MixedShimura.C.CoefficientHeightBoundsForThetaDerivatives
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace MixedShimura2.Special2
variable {g M : ℕ}

theorem thetaFun_eq : @thetaCharAtLevel g = thetaAtIndex := by
  funext M τ c z
  rw [thetaCharAtLevel, thetaChar2, thetaAtIndex, thetaWithCharacteristic2, thetaChar_eq_tsum2]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, intVecToComplex_apply, liftToIntegerVector, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem addition_formula_statement : ThetaAdditionFormula := fun g M h4 h a b c d e => by
  rw [thetaFun_eq]
  exact addition_formula_levelTheta (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, liftToIntegerVector]; omega

theorem polynomial_transfer_statement : Special2.DerivationFromBoundedRelations := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := bounded_pairing_numerators_of_inputs h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := bounded_transform_numerators_of_inputs h4 h Z c₀ c₁
  unfold thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv
  rw [thetaFun_eq]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem coefficient_bound_statement : LocalDerivativeMatrixBound := fun g M h4 h => (exists_bounded_coefficient_matrix h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold thetaRatioDirectionalDeriv
  rw [thetaFun_eq]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end MixedShimura2.IsKeyConsistent
