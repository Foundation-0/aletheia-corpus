/- Reading edition
Establishes pointwise values, the unit bound, vanishing past the depth, measurability,
band constancy on a shifted grid, and an energy bound for the window indicator family.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.I.IndependentSumGram
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.L.LogarithmicEnergyOfGridProfiles
public import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowIndicatorFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

theorem gram_eq_of_nondegenerate {Γ : Type} [Fintype Γ] (u v : StructuralData w Γ) (X X' : SampleDomain → Γ) (hX : Uniform2 X) (hX' : Uniform2 X') :
    pairing2 (u.Y X) (v.Y X) = pairing2 (u.Y X') (v.Y X') := by
  have h1 := normOf_box_sq (u.Y X) (v.Y X)
  have h2 := normOf_box_sq (u.Y X') (v.Y X')
  have e1 := TransferCertificate.normFromZero_eq_of_nondegenerate u X X' hX hX'
  have e2 := TransferCertificate.normFromZero_eq_of_nondegenerate v X X' hX hX'
  have hNormSumEq : norm2 (u.Y X ⊞₂ v.Y X) = norm2 (u.Y X' ⊞₂ v.Y X') := TransferCertificate.normFromZero_eq_of_nondegenerate (StructuralData.addFamily u v) X X' hX hX'
  rw [e1, e2, hNormSumEq] at h1
  linarith

theorem windowIndicatorSum_apply {g : ExtendedGridPoint} {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.schemeTensor i') :
    windowIndicatorSum g i₀ kl logTwoSteps α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold windowIndicatorSum
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.schemeTensor i := fun h => Set.disjoint_left.1 (g.grid_intervals_disjoint hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem windowIndicatorSum_le_one {g : ExtendedGridPoint} {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) (j : ℕ) (μ : ℝ) :
    windowIndicatorSum g i₀ kl logTwoSteps α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.schemeTensor i'
  · obtain ⟨i', h⟩ := hμ
    rw [windowIndicatorSum_apply i₀ kl logTwoSteps α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : windowIndicatorSum g i₀ kl logTwoSteps α j μ = 0 := by
      unfold windowIndicatorSum
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem windowIndicatorSum_eq_zero {g : ExtendedGridPoint} {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    windowIndicatorSum g i₀ kl logTwoSteps α j μ = 0 := by
  unfold windowIndicatorSum
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem measurable_windowIndicatorSum {g : ExtendedGridPoint} {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) (j : ℕ) :
    Measurable (windowIndicatorSum g i₀ kl logTwoSteps α j) := by
  unfold windowIndicatorSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def shiftedGrid2 (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : ExtendedGridPoint where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + logTwoSteps
  betaPos := mul_pos g.betaPos (Real.exp_pos _)
  etaPos := g.etaPos
  etaLe := g.etaLe

theorem shiftedGrid_shell_eq (g : ExtendedGridPoint) (i₀ kl logTwoSteps i : ℕ) :
    (shiftedGrid2 g i₀ kl logTwoSteps).schemeTensor i = g.schemeTensor (i + (i₀ - kl)) := by
  unfold ExtendedGridPoint.schemeTensor shiftedGrid2
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem isBandConstant_windowIndicatorSum {g : ExtendedGridPoint} {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (hkLeLam : kl ≤ i₀) (α : CoordIndex2 κ m) :
    (shiftedGrid2 g i₀ kl logTwoSteps).IsBandConstant (windowIndicatorSum g i₀ kl logTwoSteps α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [shiftedGrid_shell_eq] at hμ hμ'
    rw [windowIndicatorSum_apply i₀ kl logTwoSteps α j _ hμ, windowIndicatorSum_apply i₀ kl logTwoSteps α j _ hμ']
  · unfold windowIndicatorSum
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + logTwoSteps
        omega)
      rwa [shiftedGrid_shell_eq, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem crossEnergy_windowIndicatorSum_le {g : ExtendedGridPoint} {κ m n : ℕ} {i₀ kl logTwoSteps : ℕ} {ε : ℝ} (α : CoordIndex2 κ m) (hmn : m ≤ n)
    (hkLeLam : kl ≤ i₀) (hε : 0 < ε) (hEpsUpper2 : ε ≤ 1 / 10) (hKTwoEq2 : logTwoSteps = ⌈Real.log 2 / g.η⌉₊)
    (hKlEq2 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    crossEnergy n (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α) ≤ m * ε⁻¹ := by
  have hDiagEq : crossEnergy n (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α) =
      crossEnergy m (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α) := by
    unfold crossEnergy
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [windowIndicatorSum_eq_zero i₀ kl logTwoSteps α hj']
  rw [hDiagEq]
  refine (selfPairing_le (isBandConstant_windowIndicatorSum i₀ kl logTwoSteps hkLeLam α) (windowIndicatorSum_le_one i₀ kl logTwoSteps α)
    (measurable_windowIndicatorSum i₀ kl logTwoSteps α)).trans ?_
  have hη := g.etaPos
  have hEpsSpec := g.etaLe
  have hTenLeInvEps : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hLogInvEpsNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have hLogInvEpsLe : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [hKlEq2]
    exact Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
  have hCountLt : (logTwoSteps : ℝ) < Real.log 2 / g.η + 1 := by
    rw [hKTwoEq2]
    exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
  have hK : ((shiftedGrid2 g i₀ kl logTwoSteps).K : ℝ) * (shiftedGrid2 g i₀ kl logTwoSteps).η ≤ ε⁻¹ := by
    show ((kl + logTwoSteps : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem window_family_transfer_bound {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ}
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hS : FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α))
    (B : SampleDomain → ResidueBox (κ := κ) Q) (hB : Uniform2 B) :
    norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨hTBound, -, hETBound⟩ := hT
  have hSmallBound := (PrimePowerApproximation.IndependentSums.small sc.T sc.e hTBound hETBound).1
  have hBc := (nondegenerate_family_iff (E := fun α ω => B ω α)).1 hB
  have hEvalMem : ∀ α, (J α).Y (fun o => B o α) ∈ stabilizerSlice w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B) ^ 2 =
      ∑ α, norm2 ((J α).Y fun o => B o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hEvalMem hEvalMem
  have hΘ := hS.theta_ge_hundred
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hκ := hS.kappaLe
  have hmn : m ≤ sc.n := hS.mLeR.trans hS.r_le_n
  have hJNormSqBound : ∀ α : CoordIndex2 κ m, norm2 ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).normSq_sub_crossEnergy_le w (hBc.1 α))).2
    have h2 := crossEnergy_windowIndicatorSum_le (n := sc.n) α hmn hS.kl_le_start hS.ε_pos hS.epsBound hS.hKTwoEq hS.kl_eq
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.epsInvLe (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : CoordIndex2 κ m, norm2 ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => hJNormSqBound α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hKappaMLe : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hThetaPolyLePowEight : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have hThetaNonneg : 0 ≤ Θ := by linarith
      gcongr
    have hHundredFour : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have hFourThetaFourLeSq : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at hHundredFour; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := hFourThetaFourLeSq
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right hKappaMLe (by positivity)).trans hThetaPolyLePowEight)
  have h0 := normOf_nonneg ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem two_mul_lowDigitSum_le_succ (sc : InfiniteDepthScaling) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hTwoPowLeT : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) hTwoPowLeT (by norm_num)
  have hsplit : PrimePowerApproximation.lowDigitSum sc 5 = PrimePowerApproximation.lowDigitSum sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_add hTPos]
    norm_num
  rw [hsplit]
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum
    positivity
  nlinarith

end ZetaTheory.Filter.WindowIndicatorFamilies
