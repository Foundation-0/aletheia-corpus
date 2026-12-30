import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard

theorem halfLabelsOf : HalfLabelsOf := by
  intro X _ _ _ y z r e hr hd r0 he
  have tri : nrm y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_sq_eq, nrm_smul, coneInner_smul_left, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - nrm y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - nrm y), sq_nonneg (e ^ 2 / r)]

end AbcNumberFields.DegreeFree.Layer
