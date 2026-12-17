/- Reading edition
Computes integrals of logarithmic step weights as sums, describes the transferred weight
on top, lower and remaining coordinates, and proves inequalities controlling the energy
gain of the transfer.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.ShearedBoxFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace TransferArithmetic

theorem ceil_log_index_eq_iff {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have hMuDivHPos : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have hKEtaLtLogRatio : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt hMuDivHPos).1 hKEtaLtLogRatio
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp hMuDivHPos).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt hMuDivHPos).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp hMuDivHPos).2 h3)

theorem integral_step_eq_sum {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [ceil_log_index_eq_iff hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem energy_step_eq_sum_sq {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : WeightSystem) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    crossEnergy n (P.toBoundedStep h η) (P.toBoundedStep h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_step_eq_sum hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [WeightSystem.toBoundedStep, hμ, ↓reduceIte, sq]

theorem sum_range_cast_indicator_lt {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem sum_indicator_lt_le {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem indicator_weight_eq_sum_exp_differences {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (WeightSystem.indicatorBelow F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold WeightSystem.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← sum_range_cast_indicator_lt (hF k)]
  rfl

variable {σ Pl Rest : Type}

theorem transferred_up_apply (e : PairDecomposition Pl Rest σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : transferredIndicatorWeights e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        scaledIndicatorWeights A f (e.up π) j k - PairDecomposition.squareInterp h η lam k else scaledIndicatorWeights A f (e.up π) j k := by
  show transferredIndicatorWeights e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem transferred_lo_apply (e : PairDecomposition Pl Rest σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : transferredIndicatorWeights e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        scaledIndicatorWeights A f (e.lo π) j k + PairDecomposition.squareInterp h η lam k else scaledIndicatorWeights A f (e.lo π) j k := by
  show transferredIndicatorWeights e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem transferred_rest_apply (e : PairDecomposition Pl Rest σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    transferredIndicatorWeights e h η lam A f α j k = scaledIndicatorWeights A f α j k := by
  simp only [transferredIndicatorWeights, PairDecomposition.transferPairedWeights]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem transfer_gain_le {lam η h A φ lowerVal2 upperVal : ℝ} (hη : 0 < η) (hh : 0 < h) (hNormNonneg5 : 0 ≤ A) (hA1 : A ≤ 1)
    (hPhiNonneg : 0 ≤ φ) (hlφ : lam * φ = h * upperVal) (hUpperLe : upperVal ≤ 19 / 10) (hENonneg : 0 < lowerVal2)
    (hOrderAux8 : upperVal = lowerVal2 * Real.exp η) (hLowerEq2 : lowerVal2 = upperVal * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (upperVal - lowerVal2) + h * η * (19 / 10 * η) := by
  have hTermPos : 0 < upperVal := by rw [hOrderAux8]; exact mul_pos hENonneg (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) hENonneg.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) hTermPos.le
  rw [← hOrderAux8] at hx1
  rw [← hLowerEq2] at hx2
  have hEtaTermLeScaledDiff : η * upperVal ≤ (1 + η) * (upperVal - lowerVal2) := by nlinarith
  have hDiffLeEtaTerm : upperVal - lowerVal2 ≤ η * upperVal := by nlinarith
  have hDiffNonneg : 0 ≤ upperVal - lowerVal2 := by nlinarith [mul_pos hENonneg hη]
  have hAHNonneg : 0 ≤ A * h := mul_nonneg hNormNonneg5 hh.le
  have hHEtaNonneg : 0 ≤ h * η := (mul_pos hh hη).le
  have hProductBound7 : A * (upperVal - lowerVal2) ≤ 1 * (η * upperVal) := mul_le_mul hA1 hDiffLeEtaTerm hDiffNonneg zero_le_one
  have hWeightedDiffLe : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * upperVal) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le hPhiNonneg) (mul_nonneg hh.le hTermPos.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * upperVal) := hWeightedDiffLe
    _ = A * h * (η * upperVal) := by ring
    _ ≤ A * h * ((1 + η) * (upperVal - lowerVal2)) := mul_le_mul_of_nonneg_left hEtaTermLeScaledDiff hAHNonneg
    _ ≤ A * h * (upperVal - lowerVal2) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left hProductBound7 hHEtaNonneg,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUpperLe hη.le) hHEtaNonneg]

theorem transfer_quadratic_upper_bound {A φ : ℝ} (hA : 1 / 2 ≤ A) (hPhiNonneg : 0 ≤ φ) (hPhiLeEighth : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hPhiLeEighth) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hPhiLeEighth), sq_nonneg (A - 1 / 2)]

theorem two_mul_sub_two_sq_nonneg {A φ : ℝ} (hPhiNonneg : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg hPhiNonneg (sub_nonneg.2 hφA)]

theorem eta_mul_le_of_bound {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem transfer_error_le {h η s p c : ℝ} (hHEtaNonneg : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 hHEtaNonneg), mul_le_mul_of_nonneg_left hpc hHEtaNonneg,
    mul_nonneg hHEtaNonneg (hp0.trans hpc)]

theorem sqrt_ratio_lower_bound {η Q Q' : ℝ} (hη : 0 ≤ η) (hScaledQLe : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hScaledQLe hη])


end TransferArithmetic

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
