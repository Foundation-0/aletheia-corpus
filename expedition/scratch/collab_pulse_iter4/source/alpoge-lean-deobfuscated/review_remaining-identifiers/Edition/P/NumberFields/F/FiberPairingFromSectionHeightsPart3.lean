/- Reading edition
Sums section evaluation height bounds over filtration steps, using truncated pairing and
first moment identities to obtain a local fiber pairing lower bound.
-/

import P.NumberFields.L.LocalSectionAndFiberPairingBoundsPart3
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.I.IntegerStepFiltrationBounds

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace FiberLocalPairingLowerBound

variable (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k)

theorem localHeight_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.localHeight ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.bracket2 ℓ).volume3 n = 0) :
    A.B.localHeight ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem local_b_eq_sum_height (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) {n : A.X ℓ} (hn : (A.bracket2 ℓ).volume3 n = 0) :
    (A.bracket2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.localHeight ℓ (y.step i) n := by
  rw [(A.bracket2 ℓ).busemann_eq_integral y ((grid_bounded_one_iff_integer_step.2 hy).finite_range2 one_pos) n hn]
  simp only [← A.B.embeddingEq]
  exact hy.integral_eq_sum (fun S => A.B.localHeight ℓ S n) (localHeight_bot A ℓ n) (localHeight_top_of_volume_zero A ℓ hn)

theorem cast_ev_eq_evalRow (u : ℤ) (e : ℕ) : intMatrixCast A.F (EvaluationDefects.ev u e) = evalRow ((u : A.F), 1) e := by
  ext r i
  simp [evalRow]

theorem sum_step_index_eq_sum_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, f (E.stepIndex i) =
    ∑ e ∈ Finset.range (2 * E.degree2), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.degree2 - i).toNat) (fun e => E.degree2 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.stepIndex, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_rho_eq_radius_add_first_moments : ∑ e ∈ Finset.range (2 * E.degree2), E.rho2 (e + 1) = E.degree2 + ∑ v, (E.z v).mean2 := by
  have hE0Spec := E.dim_sections_shift 0
  have zero : FiniteRankModel.size2 (E.sectionSubmodule 0) = 0 := by rw [SubmoduleModel.Sub.eq_of_isEmpty (E.sectionSubmodule 0) ⊥, FiniteRankModel.dim_bot]
  rw [zero_add (2 * E.degree2)] at hE0Spec
  refine (Finset.sum_range_sub (fun e => FiniteRankModel.size2 (E.sectionSubmodule e)) _).trans ?_
  rw [zero, hE0Spec, A.mass2, Finset.sum_add_distrib]
  simp [Data2.degree2, add_comm]

theorem truncated_pairing_generated_zero (z : A.M.F) (R : ℕ) : (E.generatedFamily 0).truncatedLocalPairing 1 z R = 0 := by
  have e : E.generatedFamily 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e' => (E.saturatedFamily_zero_eq_bot e').trans (SaturatedFamily.const_bot_apply e').symm)
  rw [e, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const, sigmaTensor_bot, bot_inf_eq, FiniteRankModel.dim_bot, FiniteRankModel.dim_bot,
    mul_zero, sub_zero]

theorem truncated_pairing_of_large_degree {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) {e : ℕ} (he : 2 * E.degree2 < e) :
    (E.generatedFamily e).truncatedLocalPairing 1 z R = z.mean2 := by
  have top : E.generatedFamily e = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e' => (E.saturatedFamily_eq_top_of_large he e').trans (SaturatedFamily.const_top_apply e').symm)
  rw [top, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const, sigmaTensor_top, top_inf_eq, jetStepSpace, rank_sigmaTensor,
    Fin.sum_univ_eq_sum_range fun i => FiniteRankModel.size2 (z.step (R - i)), ← hz.state_comparison_of_same_subset, FiniteRankModel.mass2, add_sub_cancel_right]

theorem truncated_pairing_eq_sum_sub_moment {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) : (E.h A.mass2).truncatedLocalPairing 1 z R =
    ∑ e ∈ Finset.range (2 * E.degree2), (E.generatedFamily (e + 1)).truncatedLocalPairing 1 z R - E.degree2 * z.mean2 := by
  have ae : (fun a : ℝ => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a < 0 then z.mean2 else 0) =ᵐ[volume]
      fun a => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a ≤ 0 then z.mean2 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, (if (i : ℝ) ≤ 0 then z.mean2 else 0) = E.degree2 * z.mean2 := by
    have : (Finset.Ioc (-(E.degree2 : ℤ)) E.degree2).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.degree2 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_step_index_eq_sum_range A E fun e => (E.generatedFamily e).truncatedLocalPairing 1 z R]
  · simp only [div_one, one_mul, Data2.stepIndex, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.degree2 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [truncated_pairing_of_large_degree A E hz (by rw [Data2.stepIndex]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.stepIndex a = 0 by rw [Data2.stepIndex]; omega, truncated_pairing_generated_zero,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end FiberLocalPairingLowerBound

open FiberLocalPairingLowerBound in
theorem fiber_pairing_of_section_heights (h : SectionEvalLocalHeightLowerBound) : FiberLocalPairingLowerBound := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have hOffEstimate := E.supportFiltration_eval_boundedBy hoff.1
  rw [E.supportFiltration_eval_of_adapted hoff] at hOffEstimate
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.degree2)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_b_eq_sum_height A ℓ hOffEstimate ((A.bracket2 ℓ).center_properties _ 0).2.1]
  simp only [E.eval_step_eq_map hoff, ← cast_ev_eq_evalRow]
  rw [sum_step_index_eq_sum_range A E fun e => A.B.localHeight ℓ ((E.sectionSubmodule e).map (intMatrixCast A.F (EvaluationDefects.ev u e))) _, truncated_pairing_eq_sum_sub_moment A E hz, totalZeroEvalDefect]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_rho_eq_radius_add_first_moments A E]
  ring

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
