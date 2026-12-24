/- Reading edition
Combines bounded field, Lie chart and projective height hypotheses to establish the
auxiliary witness statement used in the uniform height transfer.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.PureShimura.A.AlgebraicityFromBoundedConjugates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.CoordPolynomial
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.Datum2 HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H
open PureShimura2.heightSubmodule hiding flagWeightsSatisfy
open PureShimura2.heightSubmodule.P
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2 sameValueAt_of_dvd)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem ringEquiv_eval)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open scoped IntermediateField

theorem assemble_height_witness_bound (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) (g : PureShimuraBounds2.heightSubmodule.ExistsWronskianGaloisScalar) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (wz : WronskianNonvanishing) (pc : LinearGroup.hasSizeBound)
    (hk : LinearGroup.ProjectiveHeightLaws) : PureShimuraBounds2.heightSubmodule.GaloisEquivThetaRatios := fun F D C R k hI hKCondition => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, hThetaCondition, e⟩ := (kf R sd.1).2.2.2
  have hThetaSpec : zFamily C θ := ⟨hThetaCondition, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | PureShimuraBounds2.flagWeightsSatisfy R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq hThetaSpec e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have hPowEqBasePow : ∀ γ x, D.idx5 γ x ^ k = D.idx5 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, D.idx5 (domainActionMatrix D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, D.idx5 (domainActionMatrix D γ) x ^ k = D.idx5 (domainActionMatrix D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((hKCondition i).2 γ a x b).symm.trans ((automorphic_of_tuple_coord w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, exceptionRateNNReal C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ base_point_mem_domain)
    obtain ⟨I, hI⟩ : ∃ I, PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ base_point_mem_domain).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, exceptionRateNNReal C i₀ x ^ d * exceptionRateNNReal C i x = a := fun i => by
      have f := homogeneous_mul (automorphic_pow (automorphic_of_tuple_coord w i₀) d) (automorphic_of_tuple_coord w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← domainActionMatrix, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), TranscendenceData.toFiltration_smul2 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((wronskian_mul c hc ce cn (F := exceptionRateNNReal C ∘ I) base_point_mem_domain
      (automorphic_pow (automorphic_of_tuple_coord w i₀) d).1.1 fun _ => (automorphic_of_tuple_coord w _).1.1).symm.trans ((wronskian_congr_on_domain c (F' := fun l _ => a (I l)) (fun l => ha _)
        base_point_mem_domain).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := survives c hc ce base_point_mem_domain
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.bracket2 D.y₀)ᵀ * killingMatrix2 D.L ℂ * 1 = 0 := matrix_ext_of_dot_mul_vec fun u v => by
      rw [← FunctionalTranscendence.WronskianJacobian.killingForm_mulVec_mulVec, ← FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (isUnit_killingMatrix_det (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [Datum2.idx5, e2]
  refine ⟨θ, a1, hThetaCondition.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (LinearGroup.correspondenceOfDatum C) (LinearGroup.correspondenceOfDatum C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, hInvRelation⟩ := C.inv _ _ _ _ m
  have c1 : LinearGroup.IsCoherentSeq u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : LinearGroup.IsCoherentSeq v := (C.wf _ _ _ _ m').2.2.2.1
  have := LinearGroup.limMatrix_eq_of_congr (v := fun _ => 1) fun N p => LinearGroup.congr_one_mul_comm (hInvRelation N p)
  rw [LinearGroup.limMatrix_mul, LinearGroup.limMatrix_const_one] at this
  obtain rfl : β = β' := LinearGroup.injective_restrict (by
    rw [← mul_one (LinearGroup.ratMatrixToAlgebra β), ← this, ← mul_assoc, ← (LinearGroup.ratCongr_iff_limMatrix_intertwines c1 c2).1 l, (LinearGroup.ratCongr_iff_limMatrix_intertwines c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, congr_refl2⟩
  rw [hPowEqBasePow, hPowEqBasePow, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PureShimuraBounds2.heightSubmodule.CoordPolynomial
