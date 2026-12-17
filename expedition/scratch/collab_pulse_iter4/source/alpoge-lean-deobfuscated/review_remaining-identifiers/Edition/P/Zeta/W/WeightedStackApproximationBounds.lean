/- Reading edition
Combines scalar identities, weighted stack approximation estimates, and grid support
bounds with an inequality controlling the total normalized error.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.ReweightAlgebra

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.WeightedStackEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.BlockIndex3.ReweightAlgebra

variable {w : ZeroEstimates.Setup2}

theorem smul_smul3 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : StructuralData w Γ) :
    StructuralData.smul a (StructuralData.smul b y) = StructuralData.smul (a * b) y := by
  apply gradedFamily_ext
  funext X
  simp only [StructuralData.smul, smul_smul]

theorem one_smul4 {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) : StructuralData.smul 1 y = y := by
  apply gradedFamily_ext
  funext X
  simp only [StructuralData.smul, one_smul]

theorem controlledApprox_weightedStack {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : StructuralData w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : ControlledApprox y y' e) :
    ControlledApprox (descendingWeightedStack r y) (descendingWeightedStack r y') (r * Real.sqrt (r + 1) * e) := by
  unfold descendingWeightedStack
  refine controlledApprox_mono (ControlledApprox.comap2 _ (ControlledApprox.stack fun l : Fin (r + 1) => ControlledApprox.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem controlledApprox_stack_of_localProduct {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → WeightSystem}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : HasLocalProductExpansion w sc h η P (fun _ => q) D R o ε)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hqLeExp : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hLeJ3 : ∀ a, w.VanishingWeights sc Q ((P a).toBoundedStep h η))
    (J : ∀ a, w.VanishingWeights sc q ((P a).toBoundedStep h η)) :
    ControlledApprox st.y (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, ControlledApprox (st.ζ a).toStructuralData (J a).toRationalApproximantFamily.toStructuralData (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := PrimePowerApproximation.exists_regular_of_approximant hT hqLeExp (J a)
    have h1 := PrimePowerApproximation.regular_families_close hQ hLogQBound4 (hLeJ3 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine controlled_trans st.controlled_approx_of_same_point (controlledApprox_mono (ControlledApprox.stack hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.hundred_le_T))]
  ring


theorem band_index_lt_topScaleIndex {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < topScaleIndex η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have hLogDivEtaLeCutoff : Real.log 1.8 / η ≤ (topScaleIndex η : ℝ) := by
      unfold topScaleIndex
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (topScaleIndex η : ℝ) := lt_of_lt_of_le h5 hLogDivEtaLeCutoff
    have hSuccLtCutoff : k + 1 < topScaleIndex η := by exact_mod_cast h7
    omega

theorem within_bounds_of_exp_support2 {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (WeightSystem.indicatorBelow g).withinBounds m 0 (topScaleIndex η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [WeightSystem.indicatorBelow]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> simp
  · simp only [WeightSystem.indicatorBelow]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [WeightSystem.indicatorBelow] at hNonzero
    split_ifs at hNonzero with h1
    · exact band_index_lt_topScaleIndex hη (hg k (by omega))
    · exact absurd rfl hNonzero

theorem layer_profile_within_bounds {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (weightedBandProfile r g l).withinBounds m 0 (topScaleIndex η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [weightedBandProfile]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [weightedBandProfile]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [weightedBandProfile]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [weightedBandProfile] at hNonzero
    split_ifs at hNonzero with h1
    · exact band_index_lt_topScaleIndex hη (hg k (by omega))
    · exact absurd rfl hNonzero

theorem combined_error_le_mul {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (hOneLeCFour : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (hTAuxiliary : 1 / T ≤ τ) (hInvHBound : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (hAuxSign : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have hTauNonneg : 0 ≤ τ := le_trans (by positivity) hTAuxiliary
  have hFourDivEqTenInv : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have hTwoDivEqFiveInv : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have hTwoDivTMulEq : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [hFourDivEqTenInv, hTwoDivEqFiveInv, hTwoDivTMulEq, inv_mul_le_iff₀ (by positivity)]
  have hCNonneg : 0 ≤ C := by linarith
  have hSTNonneg : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have hCLeRC : C ≤ r * C := le_mul_of_one_le_left hCNonneg hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hTAuxiliary) h1]
  have hUSumLeTau : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have hVNonneg : 0 ≤ v := by linarith
  have hTauSumLeScaledV : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg hTauNonneg (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hAuxSign hSTNonneg)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 hVNonneg]
  nlinarith [hx1, hx2, hx3, hUSumLeTau, hTauSumLeScaledV]

end ZetaTheory.DefectVanishesOn.WeightedStackEstimates
