/- Reading edition
Derives the Jacobi zero locus descent statement from analytic inputs, then combines it
with structural hypotheses to prove the mixed transfer statement.
-/

import P.MixedShimura.J.JacobiZeroLociOrbitDescent
import P.MixedShimura.J.JacobiFormsFromThetaRestrictions
import P.MixedShimura.M.MixedSpecialSubvarietyLifting
import P.MixedShimura.S.SymplecticAbelianCoordinateIdentities

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (SubFamily g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem jacobi_zero_descent_holds (H : FiniteCoords) (st : ModularAndThetaFormPowerComparison) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (hGridInvariance : MumfordTateAlgebraStatement) (b1 : hBOne) (hb : isBoundedMeasurable2) (hRegimeBound : JacobiRealModelStatement) : JacobiZeroLocusStatement H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := OptimalProof.exists_jacobi_form_zero_locus H st exceptionRateNNReal b1 hRegimeBound G (hb g _ M c 𝒯 G) D (Γ := Γ) (baseForm := baseForm H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using exists_lift_first_column (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := action_mem_and_exists_diagonal_shift H hRegimeBound a hp
  have m := (lift_mem_and_project_lift H hRegimeBound hp).1
  exact (eq_zero_iff_of_proportional hh ((theta_rel_iff_exists_group_slot H hGridInvariance D (H.arithmetic_action_mem a.1.1 m) (lift_mem_and_project_lift H hRegimeBound x).1).2 ⟨1, one_mem _, t, by
    rw [CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, k, action_add_slot_of_fixesLow H a.1.1 m]⟩)).symm

theorem mixed_transfer_via_descent (hAtZero3 : AuxiliaryResults15) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hGridInvariance : MumfordTateAlgebraStatement) (hNonEmptyStep : ConjugationTransportStatement) (hStepAux26 : UnipotentDecompositionStatement) (hFinalStep8 : WeaklySpecialChartStatement)
    (hStabilizer3 : AnalyticCoveringStatement) (tr : ProjectedTransportBound) (b1 : hBOne) (go : unipotentGrowth) (hb : isBoundedMeasurable2) (mu' : ThetaModelExistence) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (al : ThetaModelSpecStatement) (hSpecial3 : ClosedZeroLocusOfGrowthBound) : MixedTransferStatement :=
  have H : FiniteCoords := ⟨hAtZero3.hLTwo, hAtZero3.hSecondAux2, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩
  mixed_transfer_of_inputs H (abelianToolkit_holds hAtZero3.hLTwo) hGridInvariance hAtZero3 hNonEmptyStep tr b1 go hb mu' quadratic_limit_of_bounded_defect al hSpecial3 (mixed_chart_statement_of_inputs hAtZero3 m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hGridInvariance hNonEmptyStep hStepAux26 hFinalStep8 hStabilizer3 b1 hb)
    (jacobi_zero_descent_holds H hAtZero3.hThetaExtension hAtZero3.hTripleForm hGridInvariance b1 hb (abelianToolkit_holds hAtZero3.hLTwo))

end MixedShimura2.ProjectiveTransfer
