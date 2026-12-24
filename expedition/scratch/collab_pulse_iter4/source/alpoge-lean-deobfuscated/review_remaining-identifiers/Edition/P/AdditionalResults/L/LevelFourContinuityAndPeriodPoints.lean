/- Reading edition
Establishes continuity of the level-four map under the matrix hypothesis and uses an
auxiliary lattice construction to obtain the period point result.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.L.LevelFourThetaTorsionRealization
import P.AdditionalResults.S.SymplecticPeriodMatrixTransformation
import P.Heights.T.ThetaAdditionLawDescent
set_option autoImplicit false

open Transcendence.K

theorem CanonicalHeights2.ThetaAdditionLaw.continuous_level_four_map {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment W) : Continuous (scaledTranslatedThetaChar 4 W) := by
  have d : Differentiable ℂ (thetaLevel 4 W) := differentiableOn_univ.1
    (analyticOnNhd_thetaLevel (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => IsHolomorphicAtIdentity.continuous2 (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => thetaLevel 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.shifted_eq_exp_smul 4 a) b

theorem CanonicalHeights2.P.theta_addition_law_and_point_data : CanonicalHeights2.MainStatement2 := by
  intro h e W c ε θ hTheta
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := CanonicalHeights2.ThetaAdditionLaw.exists_descended_addition_law_and_subgroup e (AddMonoidHom.mk' Torsion5.withTensor Jacobian2.withTensor_add) Jacobian2.denseRange_withTensor (CanonicalHeights2.ThetaAdditionLaw.continuous_level_four_map hTheta.sg) (ThetaArithmetic.T.level_four_addition_law hTheta.sg).ne (diagonalEqualizer.RowIndex.level_four_coord_eq_embedded_value hTheta)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (ThetaArithmetic.T.level_four_addition_law hTheta.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := CanonicalHeights2.ThetaAdditionLaw.eval_eq_sum_of_bihomogeneous_bidegree_two p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (ThetaArithmetic.T.standardLattice2 h) fun v l m => by
      obtain ⟨l, rfl⟩ := ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.1 m
      exact ⟨_, hTheta.sg.thetaTorsion_add_lattice (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
