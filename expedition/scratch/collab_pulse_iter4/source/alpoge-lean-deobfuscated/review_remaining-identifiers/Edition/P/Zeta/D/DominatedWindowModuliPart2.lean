/- Reading edition
Shows window indicator profiles are admissible and band-constant, geometric moduli
sequences are dominated, and combines these to produce dominated moduli carrying window
vanishing-weight families with a suitable truncation radius.
-/

module

public import P.Zeta.W.WindowFamilyDefinitions
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowFamilyDefs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

private theorem shell_index_unique (g : ExtendedGridPoint) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) :
    i = j := by
  simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.etaPos.le))
      g.betaPos.le
  by_contra hNonzero
  rcases Nat.lt_or_gt_of_ne hNonzero with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem window_profile_admissible (g : ExtendedGridPoint) (n m i₀ kl logTwoSteps : ℕ) (hmn : m ≤ n) (hK : i₀ + logTwoSteps ≤ g.K) :
    IsDecreasingProfile n (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) ∧
      g.IsBandConstant (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1)) ∧
      ∀ d μ, Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (scaleWindow g i₀ kl logTwoSteps).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.prefixProfile]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (scaleWindow g i₀ kl logTwoSteps) := by
    unfold scaleWindow
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold ExtendedGridPoint.schemeTensor; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.schemeTensor i →
      (ν ∈ scaleWindow g i₀ kl logTwoSteps ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)) := by
    intro i ν hν
    simp only [scaleWindow, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hjEq⟩
      obtain rfl := shell_index_unique g hν hjEq
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.prefixProfile]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.prefixProfile]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.prefixProfile]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.prefixProfile]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.prefixProfile]
    split_ifs
    · have hnot : μ ∉ scaleWindow g i₀ kl logTwoSteps := by
        intro hb
        simp only [scaleWindow, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, hjBad⟩ := hb
        exact hμ j (by omega) hjBad
      simp [hnot]
    · rfl

private theorem geometric_moduli_dominated {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    ZetaTheory.Filter.isModuliDominated K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hMOneLe : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have hFilterBound : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hIL : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ hMOneLe (by omega)
      have hSixPow : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [hSixPow]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum hFilterBound)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have hBMNonneg : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM hBMNonneg]
    have hCardMulLe : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (hCardMulLe.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem le_mul_mul_of_one_le {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem exists_dominated_window_moduli (hH : BandApproximantExists) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      GridParameters c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ radius9 : ℝ, Real.log radius9 ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 radius9 * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ isModuliDominated ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.VanishingWeights sc (Q' i) (Cone.prefixProfile m ((scaleWindow g i₀ kl logTwoSteps).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := exists_exponent_vanishing_weights2 hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS hSpec hW hG hτ radius9 hBound
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have he0 := sc.tPowInvPos
  have hTLeInvE : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ hTPos he0).2 (by simpa [one_div] using sc.power_bound)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := hOneLeT.trans hTLeInvE
  have hWide : GridParameters cF sc g sc.e⁻¹ := GridParameters.antitone_exponent2 hW he1 hc
  obtain ⟨⟨-, hInvBetaLeTau⟩, hWSpec⟩ := hE.width_params_exist
  have hBetaLe : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hWSpec.2.2.1
  have hOneLeBetaInvE : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le hBetaLe he1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hBetaLe hOneLeT
  have hBetaPowLe : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaInvE hc).trans hG
  have hTauLe : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.weightSum3]; norm_num)
  have hLoLeY : sc.lo ≤ sc.Y := (sc.bounded2 P₀ hP₀).1.trans (sc.bounded2 P₀ hP₀).2
  have hBetaInvEPowLeLo : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ hOneLeBetaInvE hc).trans hW.2.2.2.1
  have hOneLeY : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ hOneLeBetaInvE).trans hBetaInvEPowLeLo).trans hLoLeY
  have hYPos : (0 : ℝ) < sc.Y := by linarith
  have hBetaLeY : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ hBetaLe (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hOneLeT) _
    exact ((h1.trans h2).trans hWSpec.2.2.2.1).trans hLoLeY
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hTEqPow : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTRpowTwo : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTRpowFour : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hΘ := hS.theta_ge_hundred
  have hThetaPowLeU : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← hTEqPow, ← pow_mul, mul_comm]; exact hS.baseLe2
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have hThetaLeU : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans hThetaPowLeU
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have hMillionMulLeU : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have hHundredPowLe : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hMLeU : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.mLeR
    linarith [hS.r_le]
  have hLogYLeU : Real.log sc.Y ≤ u := hS.log_Y_le.trans hThetaLeU
  have hLogBetaLeU : Real.log g.β ≤ u := (Real.log_le_log (by linarith) hBetaLeY).trans hLogYLeU
  have hLogTLe : Real.log sc.T ≤ 4000 * u := by
    rw [hTEqPow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ hOneLeBetaMulT
  have hLogKLe : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 radius9 := le_max_left _ _
  have hLogMaxLe : Real.log (max 1 radius9) ≤ u ^ 2 := by
    have hThetaSqLe : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) hThetaLeU 2
    rcases le_or_gt radius9 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨cutoff, hCutoffEq⟩ : ∃ cutoff : ℝ, cutoff = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have hOneLeProduct2 : 1 ≤ cutoff := by
    rw [hCutoffEq]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeY) (one_le_pow₀ hOneLeBetaInvE)
  have hLogProductLe : Real.log cutoff ≤ u ^ 4 / 4 + u := by
    rw [hCutoffEq, Real.log_mul (pow_pos hYPos _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (hBetaInvEPowLeLo.trans hLoLeY)
    have h2 := hSpec
    rw [hTRpowFour] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 radius9 * K) * cutoff := ⟨_, rfl⟩
  have hOneLeExp : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 radius9 * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, hProductAux3, hProductBound4⟩ := le_mul_mul_of_one_le hOneLeExp hRK hOneLeProduct2
  rw [← hX] at hXE hProductAux3 hProductBound4
  have hX1 : 1 ≤ X := hOneLeExp.trans hXE
  have hLogXLe : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have hExpPos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have hMaxMulKPos : 0 < max 1 radius9 * K := by linarith
    rw [hX, Real.log_mul (mul_pos hExpPos hMaxMulKPos).ne' (by linarith : (0 : ℝ) < cutoff).ne',
      Real.log_mul hExpPos.ne' hMaxMulKPos.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 radius9).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have hBLe : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hCeilKLe : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have hMEq : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hMLower : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [hMEq, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have hOneLeM : (1 : ℝ) ≤ M := by rw [hMEq]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast hOneLeM
  have hLogFactorLe : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have hLogMLe : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have hMPos : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log hMPos (by rw [hMEq]; exact mul_le_mul_of_nonneg_right hCeilKLe (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hLogTermLe : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have hLogBLe : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 hBLe
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg hOneLeM
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi hLogMLe hLogMNonneg hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have hCOneULe : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have hConstLe : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have hMulLe : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left hConstLe (sq_nonneg u)
    have hQuarticLe : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have hUFourthHalfLeT : u ^ 4 / 2 ≤ sc.T := by
    rw [← hTRpowFour]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have hTermPos : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have hTermLeExp : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (hTermPos i)]
    exact Real.exp_le_exp.mpr ((hLogTermLe i).trans hUFourthHalfLeT)
  have hBLeTerm : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeM)
  have hCutoffLe : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← hCutoffEq]
    exact (hProductBound4.trans hXB).trans (hBLeTerm i)
  obtain ⟨hst, hon, hle⟩ := window_profile_admissible g sc.n m i₀ kl logTwoSteps (hS.mLeR.trans hS.r_le_n) hS.indexLe
  have hNeZero : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.varpiEq]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hWSpec.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.indexLe; omega)
      exact mul_le_mul_of_nonneg_right this g.etaPos.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ hOneLeBetaMulT (by omega)) hE.hundred_le_lam
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), hNeZero, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (hProductAux3.trans hXB).trans (hBLeTerm i)
  · rw [hTRpowTwo, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (hBLeTerm i))
  · rw [hTRpowFour]
    exact hLogTermLe i
  · exact geometric_moduli_dominated (by linarith) B M hM1 hMLower
  · exact ⟨fun i => by
      haveI := hNeZero i
      exact (hF w sc g sc.e⁻¹ hTLeInvE (by rw [inv_inv]) hWide hBetaPowLe hTauLe hInvBetaLeTau _ _ hst hon hle (hCutoffLe i) (hTermLeExp i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have hHundredLeG : 100 ≤ sc.G := by linarith [sc.threshold_le_half, sc.hundred_le_T]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end ZetaTheory.Filter.WindowFamilyDefs
