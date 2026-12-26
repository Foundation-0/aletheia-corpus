/- Reading edition
Sums the adapted evaluation inequalities using volume bounds, filtration moments and local
height identities to obtain a tower estimate with logarithmic error.
-/

import P.NumberFields.A.AdaptedEvaluationTowerBoundsPart3

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace AdaptedEvalTowerInequality
variable {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k)

theorem generated_sections3 (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem finite_basic_data_fiber {q : A.F × A.F} (hq : E.IsAdapted q) : A.isFiniteBasic (E.eval2 q) := by
  rw [← E.supportFiltration_eval_of_adapted hq]
  refine ⟨(E.generated_steps_finite_range.image (·.eval2 q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, E.eval_generatedFamily_eq_diagonal _ hq.1]
  exact SubmoduleModel.Generated.map _ (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) _ _).1

theorem supportFiltration_eval_boundedBy {q : A.F × A.F} (hq : E.IsAdapted q) : LocalModels.IsIntegerStep (E.eval2 q) E.degree2 :=
  E.supportFiltration_eval_of_adapted hq ▸ E.supportFiltration_eval_boundedBy hq.1

theorem localHeight_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.localHeight ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.bracket2 ℓ).volume3 n = 0) : A.B.localHeight ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem local_b_eq_sum_height (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) {n : A.X ℓ} (hn : (A.bracket2 ℓ).volume3 n = 0) :
    (A.bracket2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.localHeight ℓ (y.step i) n := by
  have hy' := grid_bounded_one_iff_integer_step.2 hy
  have integral : (A.bracket2 ℓ).b y n = ∫ c, A.B.localHeight ℓ (y.step c) n := by
    simp only [(A.bracket2 ℓ).busemann_eq_integral y (hy'.finite_range2 one_pos) n hn, ArithmeticModel2.localHeight, A.B.embeddingEq]
  rw [integral, hy'.integral_eq_sum one_pos (fun S => A.B.localHeight ℓ S n) (localHeight_bot ℓ n) (localHeight_top_of_volume_zero ℓ hn) (mul_one _).ge]
  simp

theorem sum_Ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_rank_steps_eq {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step (R - j)) = R + y.mean2 := by
  rw [← hy.state_comparison_of_same_subset, A.mass2, mul_one, add_comm]

theorem sum_range_partial_sums (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_section_dim_sub_eq_norm_sq_sub {q : A.F × A.F} (hq : E.IsAdapted q) :
    ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E.sectionSubmodule j) - j * FiniteRankModel.size2 ((E.eval2 q).step (E.degree2 - j))) =
      norm2 (E.eval2 q) ^ 2 - E.degree2 ^ 2 := by
  simp only [E.dim_product_eq_sum_steps hq.1, E.supportFiltration_eval_of_adapted hq]
  rw [(supportFiltration_eval_boundedBy E hq).norm_sq_eq_weighted_step_sum, A.mass2, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_range_partial_sums,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem tower_error_le (R : ℕ) : (2 * R : ℕ) * (5 * sizeLogCost (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : sizeLogCost (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [sizeLogCost, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end AdaptedEvalTowerInequality

open AdaptedEvalTowerInequality in
theorem tower_bound_of_step_volume_and_sum (hStepIneq : AdaptedEvalStepInequality) (hVolumeUpper : EvalVolumeUpperBound) (hWeightSum8 : DegreeIndexWeightSum) : AdaptedEvalTowerInequality := by
  intro A k E p 𝔓 hc hp hd
  have int := supportFiltration_eval_boundedBy E hp
  have fin := finite_basic_data_fiber E hp
  have hBasic := sum_section_dim_sub_eq_norm_sq_sub E hp
  have hDegNonpos := A.dg.nonpos _ (generated_sections3 E 0)
  set y := E.eval2 ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (supportLinearForm E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.localHeight ℓ (y.step ((E.degree2 : ℝ) - j))
    ((A.bracket2 ℓ).nu2 ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.degree2), ((A.dg.deg (E.sectionSubmodule (j + 1)) - A.dg.deg (E.sectionSubmodule j)) +
      ht p * (FiniteRankModel.size2 (E.sectionSubmodule j) - j * FiniteRankModel.size2 (y.step ((E.degree2 : ℝ) - j))) + FiniteRankModel.size2 (y.step ((E.degree2 : ℝ) - j)) * L -
      5 * sizeLogCost (4 * E.degree2 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.degree2), (b j + A.indexWeight (y.step ((E.degree2 : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [hStepIneq A E p 𝔓 j hc hp hd, hVolumeUpper A E p j hc hp hj,
        sizeLogCost_mono (show 2 * j + 1 ≤ 4 * E.degree2 + 1 by omega)]
  have hSumEqLogSum : ∑ j ∈ Finset.range (2 * E.degree2), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.bracket2 ℓ).b y
      ((A.bracket2 ℓ).nu2 ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [local_b_eq_sum_height ℓ int ((A.bracket2 ℓ).center_properties _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_sum_range_reverse _ fun a => A.B.localHeight ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.degree2), A.indexWeight (y.step ((E.degree2 : ℝ) - j)) = -A.D y := by
    rw [hWeightSum8 A y E.degree2 fin int, neg_neg, sum_Ioc_eq_sum_range_reverse _ fun a => A.indexWeight (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * sizeLogCost _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.sectionSubmodule j), hBasic, sum_rank_steps_eq int, hSumEqLogSum, height, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [tower_error_le E.degree2]

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
