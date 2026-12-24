/- Reading edition
Compares square roots of the original and modified weight energies and bounds the energy
drop using paired weight differences and an explicit error.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.W.WeightTransferArithmetic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferArithmetic

theorem stage_energy_comparison_and_drop {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : InfiniteDepthScaling}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) ≤
        Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) ∧
      Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) ≤
        Real.sqrt (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f))) ∧
      IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f)) ≤ m * Fintype.card σ ∧
      lam * (IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f)) - IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.t_pos) hH.heightBound7
  have hEtaPos : 0 < η := hH.etaPos
  have hLamPos : 0 < lam := by linarith [hH.hScaleBound32]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.hHalfLeA
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.a_le_one
  have hKZeroNonneg : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.kZeroNonneg
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have hDecimalEqFraction : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [hDecimalEqFraction] at h1
    exact h1
  have hKOneEtaLe : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with hS4
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [hS4, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg hKZeroNonneg hEtaPos.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have hExpSuccLe : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [hS4] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 hEtaPos.le)).trans hr
  have hSquareInterpCoe : ∀ k : ℤ, (PairDecomposition.squareInterp h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) hLamPos.le)
  have hSquareInterpNonneg : ∀ k : ℤ, (0 : ℝ) ≤ PairDecomposition.squareInterp h η lam k := fun k => (PairDecomposition.squareInterp h η lam k).2
  have hPhiLeEighth : ∀ k ∈ S, (PairDecomposition.squareInterp h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [hSquareInterpCoe, div_le_iff₀ hLamPos]
    linarith [mul_le_mul_of_nonneg_left (hExpSuccLe k hk) hh.le, hH.hScaleBound32]
  have hlφ : ∀ k : ℤ, lam * (PairDecomposition.squareInterp h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [hSquareInterpCoe]; field_simp
  have hIndicatorCoe : ∀ α j k, (scaledIndicatorWeights A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [scaledIndicatorWeights, scaleWeights2, WeightSystem.indicatorBelow]
    split_ifs <;> simp
  have hIndicatorZeroOffS : ∀ α j k, k ∉ S → scaledIndicatorWeights A f α j k = 0 := by
    intro α j k hk
    by_contra hNonzero
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k hNonzero))
  have hIncreaseMem : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := hIndicatorZeroOffS (e.up π) (f (e.lo π) k) k hk
    have h1 : (scaledIndicatorWeights A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [hIndicatorCoe, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have hModifiedZeroOffS : ∀ α j k, k ∉ S → transferredIndicatorWeights e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (hIncreaseMem π k hc.2)
      fin_cases i
      · show transferredIndicatorWeights e h η lam A f (e.up π) j k = 0
        rw [transferred_up_apply e h η lam A f π j k, if_neg hc]
        exact hIndicatorZeroOffS _ j k hk
      · show transferredIndicatorWeights e h η lam A f (e.lo π) j k = 0
        rw [transferred_lo_apply e h η lam A f π j k, if_neg hc]
        exact hIndicatorZeroOffS _ j k hk
    · push_neg at hα
      rw [transferred_rest_apply e h η lam A f α hα]
      exact hIndicatorZeroOffS α j k hk
  have hP : IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (scaledIndicatorWeights A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f α j k : ℝ) ^ 2 := by
    unfold IsAdmissibleZeta.totalSelfEnergy boundedStepFamily
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => energy_step_eq_sum_sq hh hEtaPos sc.n (scaledIndicatorWeights A f α) S (hIndicatorZeroOffS α)
  have hP' : IsAdmissibleZeta.totalSelfEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (transferredIndicatorWeights e h η lam A f α j k : ℝ) ^ 2 := by
    unfold IsAdmissibleZeta.totalSelfEnergy boundedStepFamily
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      energy_step_eq_sum_sq hh hEtaPos sc.n (transferredIndicatorWeights e h η lam A f α) S (hModifiedZeroOffS α)
  have hPairSqDiff : ∀ π k j,
      ((scaledIndicatorWeights A f (e.up π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((scaledIndicatorWeights A f (e.lo π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [transferred_up_apply e h η lam A f π j k, transferred_lo_apply e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, hCountBound7⟩ := hc
      have hu : (scaledIndicatorWeights A f (e.up π) j k : ℝ) = A := by
        rw [hIndicatorCoe, if_pos (by omega), mul_one]
      have hl : (scaledIndicatorWeights A f (e.lo π) j k : ℝ) = 0 := by
        rw [hIndicatorCoe, if_neg (by omega), mul_zero]
      have hφA : PairDecomposition.squareInterp h η lam k ≤ scaledIndicatorWeights A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [hPhiLeEighth k (hIncreaseMem π k hCountBound7)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have hSumIdentity : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.stage_identity (e.up π) k
      have := hH.mLeN
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (transferredIndicatorWeights e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (transferredIndicatorWeights e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((scaledIndicatorWeights A f (e.up π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((scaledIndicatorWeights A f (e.lo π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((scaledIndicatorWeights A f (e.up π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((scaledIndicatorWeights A f (e.lo π) j k : ℝ) ^ 2 - (transferredIndicatorWeights e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => hPairSqDiff π k j, hSumIdentity π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z hDataZ
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply hDataZ
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have hSumUpLe : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z hDataZ
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg hDataZ
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (transferredIndicatorWeights e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [transferred_rest_apply e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f α j k : ℝ) ^ 2 with hQDef
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (transferredIndicatorWeights e h η lam A f α j k : ℝ) ^ 2 with hFactorsDef
  set increaseSum := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0) with hSumRewrite
  have hQNonneg : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hIncreaseSumNonneg : 0 ≤ increaseSum := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact two_mul_sub_two_sq_nonneg (hSquareInterpNonneg k) (by linarith [hPhiLeEighth k hk])
    · exact le_refl 0
  have hIncreaseSqSumLeQ : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (hSumUpLe (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.stage_identity (e.up π) k
        have := hH.mLeN
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (scaledIndicatorWeights A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [hIndicatorCoe, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hContributionLeQ : increaseSum ≤ 7 / 16 * Q := by
    calc increaseSum ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact transfer_quadratic_upper_bound hA2 (hSquareInterpNonneg k) (hPhiLeEighth k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left hIncreaseSqSumLeQ (by norm_num)
  have hSqSumLeCardMulM : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (scaledIndicatorWeights A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (scaledIndicatorWeights A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (scaledIndicatorWeights A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [hIndicatorCoe]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := sum_indicator_lt_le (hH.stage_identity α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have hQLeCardProduct : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => hSqSumLeCardMulM α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [indicator_weight_eq_sum_exp_differences _ (hH.stage_identity (e.up π)), indicator_weight_eq_sum_exp_differences _ (hH.stage_identity (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.pairStepBounds π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (PairDecomposition.squareInterp h η lam k : ℝ) - 2 * (PairDecomposition.squareInterp h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have hExpSuccEqMul : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have hExpEqSuccMulNeg : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact transfer_gain_le hEtaPos hh (NNReal.coe_nonneg A) hA1 (hSquareInterpNonneg k) (hlφ k) (hExpSuccLe k hk) (Real.exp_pos _) hExpSuccEqMul hExpEqSuccMulNeg
    · have hpos := mul_pos (mul_pos hh hEtaPos) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) hEtaPos)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * increaseSum / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [hSumRewrite, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have hWeightedIncreaseSum : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((WeightSystem.indicatorBelow (f (e.up π))).wt η m k₀ k₁ - (WeightSystem.indicatorBelow (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hCardPlLeCardSigma : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have hHEtaNonneg : 0 ≤ h * η := (mul_pos hh hEtaPos).le
  have hCountBound7 := transfer_error_le hHEtaNonneg hcard (Nat.cast_nonneg (Fintype.card Pl)) hCardPlLeCardSigma
  have hNineSixteenthsQLe : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrt_ratio_lower_bound hEtaPos.le hNineSixteenthsQLe
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hEtaPos.le)
  · exact eta_mul_le_of_bound hEtaPos.le hQLeCardProduct hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * increaseSum / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, hWeightedIncreaseSum, hCountBound7]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
