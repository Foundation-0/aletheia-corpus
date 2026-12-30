module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ThetaSeries

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma thetaConstant_eq_weightedThetaSeries_one (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) : thetaConstant M τ c = weightedThetaSeries M 1 τ c := by
  unfold thetaConstant thetaFunction weightedThetaSeries
  refine tsum_congr fun n => ?_
  simp [weightedThetaTerm]
  rfl

private lemma weightedThetaSeries_C_mul (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) :
    weightedThetaSeries M (C a * Q) τ c = a * weightedThetaSeries M Q τ c := by
  unfold weightedThetaSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [weightedThetaTerm, eval_mul, eval_C, mul_assoc]

private lemma sum_single_mul_X (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma quadraticWeight_siegelDirection (p : SiegelIndex g) :
    quadraticWeight (siegelDirection p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [quadraticWeight, siegelDirection, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, sum_single_mul_X, map_mul, map_ofNat]
  ring

theorem thetaDerivMomentOf_holds : ThetaDerivMomentOf := by
  intro hreg g M τ c
  refine ⟨thetaConstant_eq_weightedThetaSeries_one M τ c, fun hτ p => ?_⟩
  have hfun : (fun t : ℂ => thetaConstant M (τ + t • siegelDirection p) c) =
      fun t : ℂ => weightedThetaSeries M 1 (τ + t • siegelDirection p) c :=
    funext fun t => thetaConstant_eq_weightedThetaSeries_one M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (siegelDirection p)
  have hne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold thetaConstantDeriv
  rw [hfun, hd.deriv, one_mul, quadraticWeight_siegelDirection, weightedThetaSeries_C_mul,
    mul_div_cancel_left₀ _ hne]

end AbcNumberFields.ThetaHeights
