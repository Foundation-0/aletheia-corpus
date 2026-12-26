/- Reading edition
Establishes finiteness, integer steps, and first moments of adapted fibers, identifies
evaluation kernels and images, and derives a squared norm identity.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

namespace AdaptedFiberIdentities
variable {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem linear_form_apply_pair (C : A.SaturatedFiltration k R H N z) (v : Fin k) (a b : A.F) : C.E.ratio_scalar_descends v (a, b) = a - (N v : A.F) * b := by
  simp [LocalModels.Data2.ratio_scalar_descends, C.E.cast v, C.mappedLift v, intMatrixCast, ClassWordReduction.branchSpace]
  ring

theorem agreeOff (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.IsAdapted ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [linear_form_apply_pair, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem adapted_neg_pair (C : A.SaturatedFiltration k R H N z) {a b : A.F} (hp : C.E.IsAdapted (a, b)) : C.E.IsAdapted (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [linear_form_apply_pair] at h ⊢
    linear_combination -h

theorem total_radius_eq_mul2 (C : A.SaturatedFiltration k R H N z) : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]

theorem cast_eval_row (s : A.CoordPolynomial) (Q e : ℕ) :
    toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e) = LocalModels.evalRow ((s : A.F), (Q : A.F)) e := by
  rw [toFieldMatrix, LocalModels.map_evalRow]
  simp

theorem cast_shift_matrix (s : A.CoordPolynomial) (Q e : ℕ) :
    toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e) = LocalModels.shiftMatrix (Q : A.F) (-(s : A.F)) e := by
  rw [toFieldMatrix, LocalModels.map_shiftMatrix]
  simp

theorem fin (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) : A.isFiniteBasic (C.E.eval2 p) := by
  rw [← C.E.supportFiltration_eval_of_adapted hp]
  refine ⟨(C.E.generated_steps_finite_range.image (·.eval2 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, C.E.eval_generatedFamily_eq_diagonal _ hp.1]
  exact SubmoduleModel.Generated.map _ (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) _ _).1

theorem isIntegerStep_even_smul (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) : LocalModels.IsIntegerStep (C.E.eval2 p) (k * R) := by
  rw [← C.E.supportFiltration_eval_of_adapted hp, ← total_radius_eq_mul2 C]
  exact C.E.supportFiltration_eval_boundedBy hp.1

theorem mean2 (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) : (C.E.eval2 p).mean2 = ∑ v, (z v).mean2 := by
  rw [← C.E.supportFiltration_eval_of_adapted hp, C.E.supportFiltration_degree_eq_sum hp.1]
  simp [C.component2]

theorem int_kernel_eq_inf_ker_of_smul (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.sectionSubmodule (j + 1) ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sectionSubmodule j).map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) j)) := by
  have hp := agreeOff C hs hQ
  rw [cast_eval_row, cast_shift_matrix, LocalModels.comap_evalRow_bot_eq_map_shiftMatrix hp.1, ← C.E.sections_comap_linear (adapted_neg_pair C hp) j, SubmoduleModel.Sub.map_comap_eq2,
    inf_comm]

theorem int_image_eq_map_of_smul (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.sectionSubmodule (j + 1)).map (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) =
      (vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := agreeOff C hs hQ
  have idx : C.E.stepIndex ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [LocalModels.Data2.stepIndex, total_radius_eq_mul2, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [vectorJet, C.E.eval_step_eq_map hp, cast_eval_row]
  exact congrArg (fun e => (C.E.sectionSubmodule e).map (LocalModels.evalRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_range_sum_range_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_dim_sub_weighted_dim_eq_norm_sq_sub (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FiniteRankModel.size2 (C.E.sectionSubmodule j) - j * FiniteRankModel.size2 ((C.E.eval2 p).step ((k * R : ℕ) - (j : ℝ)))) =
      norm2 (C.E.eval2 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.dim_product_eq_sum_steps hp.1, C.E.supportFiltration_eval_of_adapted hp, total_radius_eq_mul2 C]
  rw [(isIntegerStep_even_smul C hp).norm_sq_eq_weighted_step_sum, A.mass2, mul_one, Finset.sum_sub_distrib, sum_range_sum_range_eq_weighted_sum, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end AdaptedFiberIdentities

theorem adapted_fiber_identities : AdaptedFiberIdentities := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := AdaptedFiberIdentities.agreeOff C hs hQ
  ⟨AdaptedFiberIdentities.fin C hp, AdaptedFiberIdentities.isIntegerStep_even_smul C hp, AdaptedFiberIdentities.mean2 C hp,
    fun j => ⟨AdaptedFiberIdentities.int_kernel_eq_inf_ker_of_smul C hs hQ j, AdaptedFiberIdentities.int_image_eq_map_of_smul C hs hQ j⟩, AdaptedFiberIdentities.sum_dim_sub_weighted_dim_eq_norm_sq_sub C hp⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
