/- Reading edition
Constructs lifts of level witness data with bounded integer steps and total degree,
controlling their reduction errors at most good primes.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace levelWitnessLift

theorem sum_eq_two_add_half (k : ℕ) : ∑ v : Fin (k + 2), (exists_rounded_average v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [exists_rounded_average, Fin.val_succ]
  ring

end levelWitnessLift

theorem approximate_weighted_points : levelWitnessLift := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hFirstBound hSecondBound
  have ok := hs.ok
  obtain ⟨C', rfl, hMeasurable2⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction (C₀ :=
      10) hA le_rfl 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  have hMeasurable2 := ArithmeticCore.Scales.eventually_scale_iff.1 hMeasurable2 s ok
  have hw := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_unitIntervalModel s ok
  have hEventually := ArithmeticCore.Scales.eventually_scale_iff.1 (ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda
      8 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
    (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))) s ok
  obtain ⟨ht, hScalePos, hScaleSpec⟩ := ArithmeticCore.Scales.eventually_scale_iff.1 ArithmeticCore.Scales.eventually_scale_pos s ok
  rw [pow_one] at hEventually
  have hlo : 0 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lamLower]
  have e : (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) = lo (ArithmeticCore.Scales.etaOfScale s) s.lam :=
      Real.coe_toNNReal _ hlo
  have hJGeOne : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hReductionBound⟩ := hMeasurable2 U.y₁ U.y₂ _ _ _ _ U.hRatOne U.hRatTwo (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (ArithmeticCore.Scales.tOfScale s + 1 +
      (ArithmeticCore.Scales.tOfScale s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (ceilSeventhPower (ArithmeticCore.Scales.tOfScale s) + 2), ∃ u,
      A.isFiniteBasic u ∧ IsDiscreteBounded u 1 R ∧
      d.D u ≤ exists_rounded_average v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (exists_rounded_average v •
          c • w) ≤ 2 ∧ |u.firstMoment| ≤ 2 := by
    intro v
    have hRoundedLeOne : (exists_rounded_average v : ℝ) ≤ 1 := by unfold exists_rounded_average; split_ifs <;> norm_num
    obtain ⟨u, fin, hUBounded, hD, hApprox, mean⟩ := (hz.smul hA (exists_rounded_average v)).discretize hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (ArithmeticCore.Scales.tOfScale s + 1 +
            (ArithmeticCore.Scales.tOfScale s + 1) + 1) := by positivity
        nlinarith [(exists_rounded_average v).2])
    exact ⟨u, fin, hUBounded, hD, by simpa using hApprox, by simpa using mean⟩
  choose u fin hUBounded hD hApprox mean using round
  have hCoordZero : ∀ v, (exists_rounded_average v • U.g v • c • w).firstMoment = 0 := fun v => by
    rw [Filtration2.firstMoment_smul, (smul_preserves_law_moment _ _).2, hz.mean, mul_zero]
  have hDistLeTwo : ∀ v, dist (U.g v • u v) (exists_rounded_average v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (exists_rounded_average v), _root_.dist_smul]
    exact hApprox v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm2 (c • w), ?_, fun v => ⟨(fin v).actOn _,
    grid_bounded_one_iff_integer_step.1 ((action_preserves_bounds_and_grid (U.g v)).2
        (hUBounded v)), by rw [(smul_preserves_law_moment _ _).2]; exact mean v, by rw [norm2, norm2,
        ← _root_.dist_smul (U.g v) (c • w) 0, action_zero], hDistLeTwo v,
    (dist_center_le (mass_sub_eq_one A) _ (hCoordZero v)).1.trans (hDistLeTwo v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.D_actOn _ (fin v)
      _ ≤ ∑ v, (exists_rounded_average v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, levelWitnessLift.sum_eq_two_add_half, e, total_layout_size_le]
        push_cast
        ring
  · have hti : lo (ArithmeticCore.Scales.etaOfScale s) s.lam * s.invLambdaPow 1 ≤ 1 := by
      rw [Sc.invLambdaPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.hApproxFirst.conj2 U.lift₂).conj2 hReductionBound).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduce_smul_action]
    refine LevelStepLifting.shiftedStep_approx_rename (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.hLocX U.hLoc18
        (fun E E' hE hEPrime => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [LevelStepLifting.shiftedStep, TowerTransport.pushforward_smul,
        TowerTransport.pushforward_add, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_box_le_add_dist _ _ ((𝒮 p).pushforward
        ((𝒮 p).T.interpolated j 1 E))
      ((𝒮 p).pushforward ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hEPrime]

end ArithmeticCore.E.PrimeLifting
