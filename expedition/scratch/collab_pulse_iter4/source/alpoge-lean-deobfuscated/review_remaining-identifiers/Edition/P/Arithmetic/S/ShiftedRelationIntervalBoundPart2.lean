/- Reading edition
Combines local bounds on sums of shifted relations with global estimates to derive the
interval bound from a valuative certificate.
-/

import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancyPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

theorem sum_local_shifted_rel_le_total_local_defect (h5 : ValuativeCertificate) {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {s : ℤ} {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.IsAdapted (0, 1)) (h1 : E.IsAdapted ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ) ((E.eval2 (0, 1)).step a)
      ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ EvaluationDefects.totalLocalDefect E ℓ := by
  set f : ℤ → ℝ := fun a => LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ) ((E.eval2 (0, 1)).step a)
    ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := by
    have h := E.toData2.supportFiltration_eval_boundedBy (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.supportFiltration_eval_of_adapted h0] at h
  have hI1 : LocalModels.IsIntegerStep (E.eval2 ((s : ℚ), 1)) E.degree2 := by
    have h := E.toData2.supportFiltration_eval_boundedBy (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.supportFiltration_eval_of_adapted h1] at h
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
      have e1 : (E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.eval2 ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.degree2 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, LocalRelations.localShiftedRel, e0,         e1, Closed2.joinShiftedUnit]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.degree2 : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.degree2 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.degree2 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.eval2 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.eval2 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, LocalRelations.localShiftedRel, e0, ArithmeticModel.lift_bot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hPadicEq : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hShiftedTermLe : ∀ j ∈ Finset.range (2 * E.degree2),
      f ((E.degree2 : ℤ) - j) ≤ A.localDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) := by
    intro j _
    have hH5 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hPadicEq] at hH5
    have hNonzero : A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) ≠ ⊤ :=
      ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin (j + 1)))
    simp only [hf, LocalRelations.localShiftedRel, ArithmeticModel.localDefect_eq_toReal]
    push_cast
    exact ENNReal.toReal_mono hNonzero hH5
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.degree2), f ((E.degree2 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.degree2), A.localDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1)) :=
        Finset.sum_le_sum hShiftedTermLe
    _ = EvaluationDefects.totalLocalDefect E ℓ := rfl

theorem interval_bound_of_local_and_global : IntervalBoundOfLocalAndGlobalBounds := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => Preliminaries.weightedShiftedRelation A u G ((E.eval2 (0, 1)).step a)
    ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ DegreeBound3 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ GrowthScaleModels.FinitePlace2.supportFunction u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            LocalRelations.localShiftedRel ℓ ((G : ℝ) * u.factorization ℓ) ((E.eval2 (0, 1)).step a)
              ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, Preliminaries.weightedShiftedRelation, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ GrowthScaleModels.FinitePlace2.supportFunction u, Real.log ℓ * EvaluationDefects.totalLocalDefect E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_local_shifted_rel_le_total_local_defect h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ GrowthScaleModels.FinitePlace2.supportFunction u, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ DegreeBound3 d E := h1 A d k E h0 _
  have hNonzero : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNonzero (f := fun a => (L : ℝ) * f a)
    (g := fun _ => DegreeBound3 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end ArithmeticCore.E.IsAdmissibleZeta
