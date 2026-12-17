/- Reading edition
Combines the indexed mixed coordinate model hypothesis with optimal subvariety and
auxiliary construction inputs to establish scheme conjugation compatibility.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.T.ThetaConjugacyForProductSchemes

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura3.ThetaConjugacy
open PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel PureShimura2.L PureShimura2.Datum2 Matrix Module
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (GaloisRelated)
variable {D D' E : Datum2} {σ : ℂ ≃+* ℂ} {T : GaloisCorrespondence2 D} {T' : GaloisCorrespondence2 D'} {P : GaloisCorrespondence2 E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.MixedCoordinateModels.scheme_conjugation_compatibility {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (y : AuxiliaryConstructionInputs) (S : Scheme2) : MixedCoordinateModels.SchemeConjugationCompatibility level8 S := by
  refine fun g => ZilberPink3.holdsAtLevel.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 hDataCond B => ?_
  obtain ⟨baseWitness, al⟩ := (S.C B.D).base M M0 hDataCond
  obtain ⟨scalar, z0, hScaledIntegral⟩ := exists_algebraic_fixing_pair (MixedShimura2.mem_algebraic_numbers_iff.1 (MixedShimura2.exp_inv_two_sq_mem_algebraic_numbers M0)) al
  obtain ⟨ζ, z, f⟩ := exists_algebraic_fixing_pair z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := hScaledIntegral σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.hThetaSum g r M M0 hg.is_galois_of_algebraic_alg_closed σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 hDataCond s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := product_theta_conjugacy 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := proportional_factors_of_product (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.discriminant_ne_zero_of_adjoint h.2.1.1) (baseWitness.model.ne _ h.2.1.2)
    (projectively_equivalent_trans (projectively_equivalent_symm c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, hDelta, e'⟩ := (baseWitness.sep p c2.2.1 _ h.2.1.2).1 h2
  have hTauCoords : ∀ T ∈ MixedShimura2.siegelBlockMatrices g r, Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T) = fun k => MixedShimura2.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have hTauEq : MixedShimura2.tau2 w = MixedShimura2.tau2 T := by
    rw [(((a.l.hMatrixInput g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul]
  obtain ⟨v, m1, hVRelation⟩ := exists_conjugacy_trivial_mod_three a.G hg hDataCond s1 (τ := MixedShimura2.tau2 x.1) (τ' := MixedShimura2.tau2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine projectively_equivalent_trans (y := Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 T)) ?_ ?_
    · rw [hTauCoords _ hx.1, hTauCoords _ c1.2.1]; exact proportional_comp _ c1.2.2
    · rw [← hTauEq, hTauCoords _ g2.1, hTauCoords _ h.2.1.1, e]; exact proportional_comp _ ((((a.b.hMLeB2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨auxWitness, t1, t2⟩ := y.theta_values_galois_transform g _ _ _ B.sum_single_mul_eq
  obtain ⟨u1, hUCondition, -⟩ := t2 σ _ _ v m1 hVRelation
  obtain ⟨z', hZCondition, hZRelation, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.flipFirstBlock x) (paired_point_mem_domain hx)
  have hDeltaCondition := ((y.m0 _ (correspondenceOfDatum (S.C B.D)) σ _ _ u m).2.2.1 δ (roundedWeight_le_scaled hDataCond hDelta)).1
  rw [← e'] at hDeltaCondition
  exact abelianProd y B.levelPowerOperator_prod (P := correspondenceOfDatum (S.C B.E)) (y.hOrderAux g _ _ _ B.sum_single_mul_eq auxWitness t1 _ _) (y.pc _ _ _ (S.C B.D)) hUCondition hDeltaCondition hZRelation
end MixedShimura3.ThetaConjugacy
end
