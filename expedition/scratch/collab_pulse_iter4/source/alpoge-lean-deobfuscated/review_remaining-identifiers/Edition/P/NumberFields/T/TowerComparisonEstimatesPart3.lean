/- Reading edition
Shows local map defects of evaluation matrices are finite, bounds summed relative heights
of shifted fibers by a tower quantity, and assembles the tower comparison statement.
-/

import P.NumberFields.S.ShearedSectionsAndShiftedFiberDefectsPart3
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace TowerComparison
variable {A : LocalExpansionData} {k : ℕ}

theorem local_map_defect_ev_ne_top (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localMapDefect ℓ (EvaluationDefects.ev 0 e) (E.sectionSubmodule e) ≠ ⊤ := by
  have sum := A.dg.summable (EvaluationDefects.ev 0 e) (E.sectionSubmodule e) (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_rel_height_le_tower_bound (rescaledSupportFiber : Inputs3.ShiftedFiberRelDefectBound) (E : A.B.IntegralSupportData k) {s u : A.CoordPolynomial} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.IsAdapted (0, 1)) (h1 : E.IsAdapted ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.frobeniusRelativeValue ℓ (u ^ G) ((E.eval2 (0, 1)).step a) ((E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      Inputs3.totalZeroEvalDefect A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.frobeniusRelativeValue ℓ (u ^ G) ((E.eval2 (0, 1)).step a)
    ((E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := E.supportFiltration_eval_of_adapted h0 ▸ E.supportFiltration_eval_boundedBy h0.1
  have hI1 : LocalModels.IsIntegerStep (E.eval2 ((s : A.F), 1)) E.degree2 := E.supportFiltration_eval_of_adapted h1 ▸ E.supportFiltration_eval_boundedBy h1.1
  have hGkNonneg : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.degree2)).image (fun j : ℕ => (E.degree2 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.degree2 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.degree2 : ℝ) := by exact_mod_cast h
      have e0 : (E.eval2 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.eval2 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.eval2 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.degree2 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, ArithmeticModel2.frobeniusRelativeValue, e0, e1]
      rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.degree2 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.degree2 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.degree2 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.eval2 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.eval2 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, ArithmeticModel2.frobeniusRelativeValue, e0]
      rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le (((A.B.placeImage ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hFBound : ∀ j ∈ Finset.range (2 * E.degree2),
      f ((E.degree2 : ℤ) - j) ≤ (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1))).toReal := by
    intro j _
    have hStepBound := rescaledSupportFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, ArithmeticModel2.frobeniusRelativeValue]
    push_cast
    exact ENNReal.toReal_mono (local_map_defect_ev_ne_top E ℓ (j + 1)) hStepBound
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.degree2), f ((E.degree2 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.degree2), (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1))).toReal :=
        Finset.sum_le_sum hFBound
    _ = Inputs3.totalZeroEvalDefect A E ℓ := rfl

theorem tower_error_le (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ boxErrorTerm 2000 k R H := by
  have hLogNonneg : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold boxErrorTerm
  push_cast at hLogNonneg hsq ⊢
  nlinarith [mul_nonneg hsq hLogNonneg]

end TowerComparison

open TowerComparison in
theorem tower_comparison_holds (hReduce12 : Inputs3.TotalZeroEvalDefectBound) (rescaledSupportFiber : Inputs3.ShiftedFiberRelDefectBound) : ExistsLevelRelativeHeightBound := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.IsAdapted (0, 1) := by
    have h := Lengths.GenericFiberFiniteIntegerStep.agreeOff C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.IsAdapted ((s : A.F), 1) := Lengths.GenericFiberFiniteIntegerStep.agreeOff C hsN
  have hFiberZero : C.eval2 0 = C.E.eval2 (0, 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2]
  have hRadiusEq : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  set heightSum : ℝ := ∑ v, A.D (z v) - A.D (C.eval2 0) + boxErrorTerm 2000 k R H with hSumBound8
  set f : ℤ → ℝ := fun a => A.B.relativeHeightAwayFrom q (u ^ G) ((C.eval2 0).step a) ((C.eval2 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ heightSum := by
    classical
    set S := (GrowthScaleModels.FinitePlace2.supportFunction (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hReduce12 A C.E h0 S
    rw [hRadiusEq, C.H_eq_map_weight] at hT
    simp only [C.component2] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.frobeniusRelativeValue ℓ (u ^ G) ((C.E.eval2 (0, 1)).step a)
            ((C.E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, ArithmeticModel2.relativeHeightAwayFrom, Finset.mul_sum, LocalExpansionData.SaturatedFiltration.eval2, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * Inputs3.totalZeroEvalDefect A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_rel_height_le_tower_bound rescaledSupportFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, Inputs3.totalZeroEvalDefect A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ heightSum := by
          rw [hSumBound8, hFiberZero]
          linarith [tower_error_le k R H]
  have hIocNonempty : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hIocNonempty (f := fun a => (L : ℝ) * f a)
    (g := fun _ => heightSum) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end ArithmeticCore.NumberFields.BoxEstimates
