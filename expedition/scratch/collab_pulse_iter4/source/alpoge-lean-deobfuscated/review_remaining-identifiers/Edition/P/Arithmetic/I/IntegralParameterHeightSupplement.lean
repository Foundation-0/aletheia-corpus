/- Reading edition
Combines a shifted integral model, auxiliary polynomials, and Witt vanishing to rule out
large heights and derive the supplemental S-integral parameter bound.
-/

import P.Arithmetic.E.EffectiveGoodReductionAssembly
import P.Arithmetic.C.ControlledIntegralFactorization
import P.Arithmetic.D.DerivativeNormRootHeightBounds
import P.Arithmetic.B.BoundedIntegralHomogenizedSolutions
import P.Arithmetic.I.IntegralPolynomialRootHeight
import P.Arithmetic.G.GenusZeroParametrizationHeightTransfer
import P.NumberFields.I.IntegralRootLiftingAndWittBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial AuxiliaryTheory IsDedekindDomain
open D (evalBivariate8)
open HeightElimination (logHouse)
open NumberFields (fieldConstant2 logNorm2 nonzeroWittVanishing one_le_field_constant2 log_norm_le_log_house mem_witt_null_space_one log_root_discriminant_nonneg)

theorem thirty_mul_a_mul_N_sq_le_threshold {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ hCompat8 a N := by
  unfold hCompat8
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem ht_le_ht_shift_add_field_constant {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    StatementData.ht t ≤ StatementData.ht (t + j) + fieldConstant2 F := by
  have h₁ := genusZeroParametrizationFromModels.ht_add_le (t + j) (-(j : F))
  have h₂ : StatementData.ht (-(j : F)) = StatementData.ht (j : F) := by unfold StatementData.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold fieldConstant2
  linarith [genusZeroParametrizationFromModels.ht_nat_cast_le_log5 (F := F) j, log_root_discriminant_nonneg F]

theorem false_of_large_height_good_reduction (hE : AuxPolynomialModPStatement) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → nonzeroWittVanishing F (Fin 5) (Fin 2) 2 1 (hCompat8 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {ParameterInputIndex : (𝓞 F)[X][X]} {x y w u1 hTransBound m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (hOneLeLambda : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (hTLeH3 : T ≤ h)
    (hStageLe4 : (combinedStageValue a N : ℝ) + 1 ≤ B ^ 2) (hBLePrime : B ≤ (hCompat8 a N : ℝ)) (hBaseAux7 : 20 * μ ≤ B) (haLeMu : (a : ℝ) ≤ μ)
    (hHouseXLe : logHouse x ≤ h + Λ) (hHouseYLe : logHouse y ≤ a * (h + 3 * Λ))
    (hHouseWLe : 2 * N * logHouse w ≤ h + Λ) (hHouseLe12 : logHouse u1 ≤ h + Λ) (hHouseLe13 : logHouse hTransBound ≤ h + Λ)
    (hXSpec11 : h - 1 ≤ logNorm2 x)
    (hρ : ∀ q, (rho2 a N ParameterInputIndex m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, logHouse ((rho2 a N ParameterInputIndex m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, hTransBound] (rho2 a N ParameterInputIndex m0 q) = 0)
    (hx0 : x ≠ 0) (hMNeZero : M ≠ 0) (sM : logHouse M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)), IsUnit (σ M) → N < p →
      Good a N l p (ParameterInputIndex.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, hTransBound] i)) : False := by
  obtain ⟨k₁, -, -, -, -, hK1First, hK1Second, -⟩ := prime_threshold_complexity_bounds ha hN le_rfl
  have k₄ := thirty_mul_a_mul_N_sq_le_threshold ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hEightLe : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have hHLeMuH : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have hDenPos : 0 < 10 * μ * h := by positivity
  have hHLe5 : h ≤ 10 * μ * h := by linarith
  have hEstimate := normalized_height_le_log_bound hOneLeLambda n₃ (Nat.cast_nonneg (combinedStageValue a N)) hStageLe4 le_rfl hμ1 (hBaseAux7.trans hBLePrime)
    ((one_mul _).trans_le hXSpec11)
  rw [one_mul] at hEstimate
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have hTauNonneg : 0 ≤ τ := by positivity
  have hTauMulEq : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ hDenPos.ne'
  have hTauMuLe : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← hTauMulEq]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, hTauMulEq, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc hTauNonneg).trans hTauMuLe⟩
  have hMk : logHouse M ≤ (hCompat8 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (hCompat8 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul hBLePrime (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, hSigmaSpec, hkp, hPSpec⟩ := hC (10 * μ * h) (hTLeH3.trans hHLe5) ![x, y, w, u1, hTransBound] (rho2 a N ParameterInputIndex m0) (fun _ => 0)
    (fun _ => combinedStageValue a N + 1) (fun i => τ * wt a N i) (fun _ => combinedStageValue a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (logHouse x) hμ1 (by linarith)
      · exact hsize a (logHouse y) haLeMu hHouseYLe
      · refine hsize (1 / (2 * N)) (logHouse w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (logHouse u1) hμ1 (by linarith)
      · exact hsize 1 (logHouse hTransBound) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (hK1First.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans hHLe5)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact hEstimate⟩) hMNeZero ((log_norm_le_log_house M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, hPLast⟩ := hE a N l p hkp _ _ _ (hp p σ hSigmaSpec (lt_of_le_of_lt (hK1Second.trans k₄) hkp))
  simp only [rho_map_compatibility a N _ _ σ ParameterInputIndex m0] at h₃
  exact hPLast (hPSpec P (mem_witt_null_space_one h₁ (mul_comm τ (combinedStageValue a N : ℝ) ▸ D.mem_weight_at_most_scale hTauNonneg h₂) h₃))

theorem base_supplement_of_model_and_aux (hM : ImportedModel) (hE : AuxPolynomialModPStatement) : SIntegralPointHeightBound := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst hBounds
  obtain ⟨Y, hY⟩ : ∃ Y, Y = coefficientHeightSum2 G + Real.log (l + 1) + fieldConstant2 F + normalizedLogNormSum5 S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, hBFirst, hBSecond, hBThird, hBN, hStageLe4, -, hBaseAux7⟩ := base_bound_comparisons ha hN le_rfl
  have hBLePrime : base_proof a N 1 ≤ (hCompat8 a N : ℝ) := by unfold base_proof; exact_mod_cast thirty_mul_a_mul_N_sq_le_threshold ha hN
  simp only [Nat.cast_one, mul_one] at hBFirst hBThird
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haLeMu : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ coefficientHeightSum2 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := one_le_field_constant2 (F := F)
  have y₄ : 0 ≤ normalizedLogNormSum5 S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ParameterInputIndex, j, s', hFormula, hNondeg, hAbsIrred, hBounded, hPoint, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, hTransBound, m0, hx, hx0, hw0, hm0, hXSpec, hBoxXPolar, swapLabel, hHouseLe12, hHouseLe13, hTail, hXSpec11⟩ :=
    factorization_data_exists (2 * N) F S (t + j) Y (by omega) hφ
      (fun v hvMem => (Valuation.map_add _ _ _).trans (max_le (hBounds v hvMem) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := ht_le_ht_shift_add_field_constant t hj
  have hHeightUpperOfDiscZero := fun Λ h₁ h₂ => height_root_derivative_norm_le norm_degree_and_house_bounds_hold root_height_bound_from_log_house ha hN hFormula (Λ := Λ) h₁ h₂ hNondeg.ne (t := t + j)
  have hUpperAux := fun Λ L h₁ => bounded_integral_homogenized_point a N F ParameterInputIndex s' (t + j) x w u1 hTransBound m0 Λ L ha hN hFormula h₁ hPoint hx hXSpec
  have hMainAux := fun z Λ L => good_reduction_holds2 a N 0 F ParameterInputIndex m0 z Λ L hFormula hNondeg hAbsIrred
  generalize StatementData.ht (t + j) = h at hBoxXPolar swapLabel hHouseLe12 hHouseLe13 hXSpec11 hsub hHeightUpperOfDiscZero
  generalize ((max a 1 : ℕ) : ℝ) = μ at hBaseAux7 haLeMu
  generalize base_proof a N 1 = B at hlt hB0 hBFirst hBSecond hBThird hBN hStageLe4 hBLePrime hBaseAux7 hBounded hMainAux hUpperAux hHeightUpperOfDiscZero
  have hB : 100 ≤ B := by linarith
  have hOneLeY : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, hBPow, hNBound⟩ := height_bounds_of_pow_seventeen_le hB hOneLeY hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have hTLeH3 : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have hNYLe : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 hBFirst) (by linarith)).trans n₁
  have hbd' : Control ParameterInputIndex (B ^ 3 * Y) := fun i j =>
    (hBounded i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hYLeB3Y : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ hBPow hNBound hNYLe hbd' hYLeB3Y
  have hOneLeLambda : 1 ≤ Λ := by linarith
  have hdisc : (norm2 (up ParameterInputIndex) (derivative (up ParameterInputIndex))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := hHeightUpperOfDiscZero Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right hBSecond (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at swapLabel
  have hLogX4 : logHouse x ≤ h + Λ := by linarith
  have hHeightLe : 2 * N * logHouse w ≤ h + Λ := by push_cast at hNYLe; linarith
  obtain ⟨y, hBoxYPolar, hρ⟩ := hUpperAux Λ (h + Λ) hbd' hLogX4 hHeightLe (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, hMNonneg5, sM, hp⟩ := hMainAux ![x, y, w, u1, hTransBound] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) hLogX4 hHeightLe hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact false_of_large_height_good_reduction hE hC ha hN hB hOneLeLambda n₃ n₄ hTLeH3 hStageLe4 hBLePrime hBaseAux7 haLeMu hLogX4 (by linarith) hHeightLe
    (by linarith) (by linarith) hXSpec11
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 hMNonneg5 (by linarith) hp

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
