import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLevelInterval

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace CollisionAt

theorem abs_weight_le (ℓ ℓ' : Nat.Primes) :
    |(if ℓ' = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log ℓ' := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end CollisionAt

theorem collisionAt_of (merge : MergeInequality) (sup : TwistA.BusemannSupLe) : CollisionAt := by
  classical
  intro A y z δ R hδ fy fz hy hz ℓ n hn
  have hy' := (hy.mono_range (le_max_left R δ)).floor_range hδ
  have hz' := (hz.mono_range (le_max_left R δ)).floor_range hδ
  have h := merge A hδ (le_max_right R δ) fy fz (hy.mono_range (le_max_left R δ))
    (hz.mono_range (le_max_left R δ)) (fun S => A.B.bAt ℓ S n) (TwistWindowOf.bAt_bot A ℓ n)
    (fun ℓ' => if ℓ' = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (CollisionAt.abs_weight_le ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := TwistWindowOf.bAt_top A ℓ hn
  rw [TwistWindowOf.b_eq_integral_bAt A ℓ fy.1 hn, TwistWindowOf.b_eq_integral_bAt A ℓ fz.1 hn,
    TwistWindowOf.b_eq_integral_bAt A ℓ (fy.box fz).1 hn,
    hy'.integral_step hδ (fun S => A.B.bAt ℓ S n) (TwistWindowOf.bAt_bot A ℓ n) top le_rfl,
    hz'.integral_step hδ (fun S => A.B.bAt ℓ S n) (TwistWindowOf.bAt_bot A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_step hδ (fun S => A.B.bAt ℓ S n) (TwistWindowOf.bAt_bot A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end AbcNumberFields.DegreeFree.Laws.TwistB
