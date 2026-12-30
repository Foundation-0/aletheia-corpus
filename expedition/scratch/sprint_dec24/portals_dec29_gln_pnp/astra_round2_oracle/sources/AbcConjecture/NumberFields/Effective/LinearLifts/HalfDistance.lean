import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations HCone

namespace HalfDistance

variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * nrm x ^ 2 - nrm y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq, nrm_smul, coneInner_smul_left, hc, ip]
  ring

theorem dist_half_le (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ nrm x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ nrm x - nrm y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : nrm y ≤ nrm x + dist y x := by
    have := dist_triangle y x 0
    unfold nrm
    linarith
  have hd0 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hq0 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * nrm x - nrm y := by linarith
  have hdd : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (nrm x - nrm y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * nrm x - nrm y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0]
    nlinarith [sq_nonneg (nrm x - nrm y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end HalfDistance

theorem halfDistance : HalfDistance := fun x y e c hd hc hx => by
  have := HalfDistance.dist_half_le x y e c hd hc hx
  linarith

end AbcNumberFields.E.LiftsS
