/-
S241 live axiom audit: Challenge-spec bridges plus one print-axioms line per
comparator theorem. Permitted axioms are propext and Quot.sound only.
-/

import S241
import S241.Challenge
import S241.TaylorRing
import S241.RecipPow
import S241.GuwHessian
import S241.SchurInertia
import S241.EpochRegion

theorem bridge_polarization_spec (a b c : Int) :
    S241.Challenge.polarizationSpec a b c := by
  have hpol := S241.GuwHessian.hessian_polarization_q a b c
  simp only [S241.Challenge.polarizationSpec, S241.Challenge.quadDirC2Spec,
    S241.GuwHessian.dirD2, S241.GuwHessian.quadDirC2,
    S241.GuwHessian.hessOffDiag, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_comm, Int.mul_left_comm] at *
  omega

theorem bridge_recip_spec (w0 w1 w2 : Int) :
    S241.Challenge.recipClearedSpec w0 w1 w2 := by
  intro _hw
  have h1 := S241.RecipPow.recip_recurrence_c1 (w0, w1, w2)
  have h2 := S241.RecipPow.recip_recurrence_c2 (w0, w1, w2)
  simp only [S241.RecipPow.recipNumer] at h1 h2
  refine ⟨?_, ?_⟩ <;>
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm,
      Int.mul_left_comm] at * <;>
    omega

theorem bridge_schur2_spec (a b c : Int) :
    S241.Challenge.schur2Spec a b c := by
  intro h x1 x2
  have hpsd := S241.SchurInertia.schur2_psd a b c x1 x2 h.1 h.2
  have heq : S241.Challenge.quadForm2Spec a b c x1 x2 =
      S241.SchurInertia.quadForm2 a b c x1 x2 := by
    simp only [S241.Challenge.quadForm2Spec, S241.SchurInertia.quadForm2,
      Int.mul_comm, Int.mul_left_comm]
    omega
  rw [heq]
  exact hpsd

theorem bridge_epoch_spec (issued : List Nat) (next : Nat) :
    S241.Challenge.epochNeverIssuedSpec issued next :=
  fun h => S241.EpochRegion.fresh_epoch_not_issued issued next h

theorem bridge_hessian_schur_spec (a b c : Int) :
    S241.Challenge.hessianSchurSpec a b c := by
  intro h x y
  have hbr := S241.SchurInertia.hessian_schur_psd_bridge a b c x y h.1 h.2
  have e1 : S241.Challenge.quadDirC2Spec a b c x y =
      S241.SchurInertia.quadForm2 a b c x y := by
    simp only [S241.Challenge.quadDirC2Spec, S241.SchurInertia.quadForm2,
      Int.mul_assoc]
    omega
  rw [e1, ← S241.SchurInertia.dirD2_eq_two_quad]
  exact hbr

theorem bridge_hessian_schur_obstruction_spec (a b c : Int) :
    S241.Challenge.hessianSchurObstructionSpec a b c := by
  intro h
  have hbr := S241.SchurInertia.hessian_schur_obstruction_bridge a b c h.1 h.2
  have e1 : S241.Challenge.quadDirC2Spec a b c (-b) a =
      S241.SchurInertia.quadForm2 a b c (-b) a := by
    simp only [S241.Challenge.quadDirC2Spec, S241.SchurInertia.quadForm2,
      Int.mul_assoc]
    omega
  rw [e1, ← S241.SchurInertia.dirD2_eq_two_quad]
  exact hbr

#print axioms S241.TaylorRing.sadd_comm
#print axioms S241.TaylorRing.sadd_assoc
#print axioms S241.TaylorRing.szero_add
#print axioms S241.TaylorRing.sadd_sneg
#print axioms S241.TaylorRing.smul_comm
#print axioms S241.TaylorRing.smul_assoc
#print axioms S241.TaylorRing.smul_sadd_distrib
#print axioms S241.TaylorRing.sone_mul
#print axioms S241.TaylorRing.seed_mul_seed_c1
#print axioms S241.TaylorRing.cauchy_coeff_zero
#print axioms S241.TaylorRing.cauchy_coeff_one
#print axioms S241.TaylorRing.cauchy_coeff_two
#print axioms S241.TaylorRing.nonvacuity_taylor_ring
#print axioms S241.RecipPow.recip_cleared_identity
#print axioms S241.RecipPow.recip_recurrence_c0
#print axioms S241.RecipPow.recip_recurrence_c1
#print axioms S241.RecipPow.recip_recurrence_c2
#print axioms S241.RecipPow.recip_unique_c0
#print axioms S241.RecipPow.recip_unique_c1
#print axioms S241.RecipPow.recip_unique
#print axioms S241.RecipPow.div_cleared_identity
#print axioms S241.RecipPow.spow_one
#print axioms S241.RecipPow.seed_pow_two_deriv
#print axioms S241.RecipPow.seed_pow_three_deriv
#print axioms S241.RecipPow.seed_pow_two_second
#print axioms S241.RecipPow.nonvacuity_recip_pow
#print axioms S241.GuwHessian.quad_eval_c0
#print axioms S241.GuwHessian.quad_eval_c1
#print axioms S241.GuwHessian.quad_eval_c2
#print axioms S241.GuwHessian.quad_eval_second_deriv
#print axioms S241.GuwHessian.dirD2_e1
#print axioms S241.GuwHessian.dirD2_e2
#print axioms S241.GuwHessian.hessian_polarization_q
#print axioms S241.GuwHessian.hessian_polarization_series
#print axioms S241.GuwHessian.quadDirC2_swap
#print axioms S241.GuwHessian.nonvacuity_guw_hessian
#print axioms S241.SchurInertia.sq_nonneg
#print axioms S241.SchurInertia.nonneg_of_pos_mul_nonneg
#print axioms S241.SchurInertia.schur2_sos_identity
#print axioms S241.SchurInertia.schur2_psd
#print axioms S241.SchurInertia.schur2_obstruction
#print axioms S241.SchurInertia.det3_leading_minor_eval
#print axioms S241.SchurInertia.dirD2_eq_two_quad
#print axioms S241.SchurInertia.hessian_schur_psd_bridge
#print axioms S241.SchurInertia.hessian_schur_obstruction_bridge
#print axioms S241.SchurInertia.nonvacuity_schur_inertia
#print axioms S241.EpochRegion.combine_same_epoch_live
#print axioms S241.EpochRegion.combine_diff_epoch_none
#print axioms S241.EpochRegion.combine_not_live_none
#print axioms S241.EpochRegion.fresh_epoch_not_issued
#print axioms S241.EpochRegion.issued_ne_fresh
#print axioms S241.EpochRegion.issue_epoch_preserves_bound
#print axioms S241.EpochRegion.issue_epoch_next_not_issued
#print axioms S241.EpochRegion.useOk_of_mem
#print axioms S241.EpochRegion.useOk_false_of_not_mem
#print axioms S241.EpochRegion.strictInc_head_lt
#print axioms S241.EpochRegion.nonvacuity_epoch_region
#print axioms bridge_polarization_spec
#print axioms bridge_recip_spec
#print axioms bridge_schur2_spec
#print axioms bridge_epoch_spec
#print axioms bridge_hessian_schur_spec
#print axioms bridge_hessian_schur_obstruction_spec
