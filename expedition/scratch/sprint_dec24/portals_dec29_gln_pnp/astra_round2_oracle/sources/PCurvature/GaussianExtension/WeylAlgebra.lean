import PCurvature.Germs.Main
import Mathlib.Analysis.Polynomial.MahlerMeasure

noncomputable section
namespace PCurvatureTheory.Gain
open Polynomial Finset PCurvatureTheory.Germ
open scoped PowerSeries

theorem factorial_smul_hasse (j : ℕ) : (j.factorial : ℂ) • hasse j = (PowerSeries.derivative (R := ℂ)).toLinearMap ^ j := by
  induction j with
  | zero => ext; simp [hasse]
  | succ j ih =>
    rw [pow_succ, ← ih]
    ext y n
    have : (((n + j).succ * (n + j).choose j : ℕ) : ℂ) = ((n + j + 1).choose (j + 1) * (j + 1) : ℕ) := by rw [Nat.add_one_mul_choose_eq]
    simp [hasse, PowerSeries.coeff_derivative, Nat.factorial_succ, ← add_assoc] at this ⊢
    linear_combination -(j.factorial * PowerSeries.coeff (n + j + 1) y) * this

theorem hasseDeriv_mul_eq (Q : ℂ[X]) (y : ℂ⟦X⟧) (n : ℕ) :
    (hasseDeriv n Q : ℂ[X]) * y = ∑ p ∈ HasAntidiagonal.antidiagonal n, (-1 : ℂ) ^ p.2 • hasse p.1 (Q * hasse p.2 y) := by
  let D : Module.End ℂ ℂ⟦X⟧ := (PowerSeries.derivative (R := ℂ)).toLinearMap
  have key (n : ℕ) : ((LinearMap.mulLeft ℂ D + LinearMap.mulRight ℂ ((-1 : ℂ) • D)) ^ n) (LinearMap.mulLeft ℂ (Q : ℂ⟦X⟧)) =
      LinearMap.mulLeft ℂ ((derivative^[n] Q : ℂ[X]) : ℂ⟦X⟧) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
      refine LinearMap.ext fun y => ?_
      simp [D, PowerSeries.derivative_coe, mul_comm]
  have := congr($(key n) y)
  rw [(LinearMap.commute_mulLeft_right _ _).add_pow', ← factorial_smul_hasseDeriv] at this
  refine smul_right_injective _ (Nat.cast_ne_zero (R := ℂ).2 n.factorial_ne_zero) (Eq.trans ?_ (this.symm.trans ?_))
  · simp [← Nat.cast_smul_eq_nsmul ℂ]
  simp only [LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← HasAntidiagonal.mem_antidiagonal.1 hp, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, _root_.smul_pow, ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [D, ← factorial_smul_hasse]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_smul, mul_smul_comm, smul_smul]
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add]
  congr 1
  push_cast
  ring

theorem C_eval_eq (Q : ℂ[X]) (a : ℂ) {D : ℕ} (h : Q.natDegree < D) : C (Q.eval a) = ∑ n ∈ range D, (C a - X) ^ n * hasseDeriv n Q :=
  Polynomial.funext fun z => by
    rw [eval_C, ← taylor_eval_sub z, eval_eq_sum_range' (n := D) (by rwa [natDegree_taylor])]
    simp [eval_finsetSum, taylor_coeff, mul_comm]

theorem norm_coeff_le_mahler (Q : ℂ[X]) (j : ℕ) {k : ℕ} (h : Q.natDegree ≤ k) : ‖Q.coeff j‖ ≤ 2 ^ k * Q.mahlerMeasure :=
  (norm_coeff_le_choose_mul_mahlerMeasure j Q).trans <| mul_le_mul_of_nonneg_right
    (mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h)) (mahlerMeasure_nonneg _)

theorem exists_mahler_le (Q : ℂ[X]) {D : ℕ} (h : Q.natDegree < D) : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ Q.mahlerMeasure ≤ D * ‖Q.eval a‖ := by
  obtain ⟨a, ha, le⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (by simp) Q.continuous.norm.continuousOn
  refine ⟨a, by simpa using ha, (mahlerMeasure_le_sum_norm_coeff Q).trans ?_⟩
  rw [sum_over_range' _ (by simp) D h]
  refine (sum_le_sum (g := fun _ => ‖Q.eval a‖) fun n _ => ?_).trans (by simp)
  simpa [series_eval] using norm_coeff_series_le one_pos Q.differentiableOn (fun z hz => le (Metric.ball_subset_closedBall hz)) n

end PCurvatureTheory.Gain
