/- Reading edition
Proves an exponential size bound for binomial-matrix shifts when the shift parameter has
absolute value at most two, and bounds the image cardinality of truncated integer
encodings by exp(T).
-/

module
public import P.Zeta.C.CoordinateStackShiftAndPrefixBounds
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Bounds5

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {κ m N : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)}

theorem scaled_entropy_error_bounds {c : ℕ} (hc : 10 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hE : ScaleBounds7 c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (hKappaMLe2 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  set T := sc.T with hTEq4
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, hTPowLeBeta, -⟩ := hE.width_params_exist
  have hOneLeTPow : (1 : ℝ) ≤ T ^ c := one_le_pow₀ hOneLeT
  have hOneLeBeta : (1 : ℝ) ≤ g.β := hOneLeTPow.trans hTPowLeBeta
  have hTLeBetaT : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with hRhoDef
  have hTPowTenLeRho : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ hOneLeT hc
      _ ≤ ρ := pow_le_pow_left₀ hTPos4.le hTLeBetaT c
  have hOneLeRho : 1 ≤ ρ := le_trans (one_le_pow₀ hOneLeT) hTPowTenLeRho
  have hRhoPos : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have hMLeT : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hMDivRhoLeInvTPowNine : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ hRhoPos]
    calc (m : ℝ) ≤ T := hMLeT
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 hTPos4.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have hInvTNineLeQuarter : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ hOneLeT (by norm_num))
    simpa using this
  refine ⟨hMDivRhoLeInvTPowNine.trans hInvTNineLeQuarter, hOneLeRho, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with htDef2
  have hTauPos : 0 < sc.τ := sc.tauPos
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hELeOneDivT : sc.e ≤ 1 / T := sc.power_bound
  have hTauLeInvTPowEight : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.tauBound2
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ hTPos4]
      calc sc.e ≤ 1 / T := hELeOneDivT
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hInvTNineLeInvTEight : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTNonneg : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := hMDivRhoLeInvTPowNine.trans hInvTNineLeInvTEight
    linarith
  have hFourInvTEightLeHalf : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ hOneLeT (by norm_num))
    have hInvTPowEightLeEighth : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have hBinEntropyBound : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := bin_entropy_le_three_mul_sqrt_of_le_half hTNonneg (ht.trans hFourInvTEightLeHalf)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have hEntropyErrorBound : entropyScale t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold entropyScale
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos4.le 4)
        norm_num
        linarith
  have hELeInvTSq : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ hOneLeT (by omega)
  have hTermBound9 : 50 * sc.e + (20 * sc.e + 20 * entropyScale t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have hMKappaSuccMulBound : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add hTPos4]; norm_num
    rw [h2]
    have hMLeTSmallPow : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul hMLeTSmallPow hKappaMLe2 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← hTEq4]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hSqrtMul2 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hTPos4]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg hTPos4.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos hTPos4 _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos hTPos4 _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos hTPos4 2)))
    have hOneFiftyLeT : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.prime_power_scale_of_bounds.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [hSqrtMul2]; field_simp
      _ ≤ 1 := by rw [div_le_one hTPos4]; exact hOneFiftyLeT
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropyScale t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * entropyScale t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have hEntropyErrorNonneg : 0 ≤ entropyScale t T := Real.sqrt_nonneg _
      apply mul_le_mul hMKappaSuccMulBound hTermBound9 (by linarith) (Real.rpow_nonneg hTPos4.le _)
    _ ≤ PrimePowerApproximation.lowDigitSum sc 5 := hfin

section JetIndex

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem abs_binomialMatrix_le_pow {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (hDataZ : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |binomialMatrix a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have hSizePos2 : 0 ≤ R := (abs_nonneg _).trans (hDataZ 0)
  have hTermBound9 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (hDataZ j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : binomialMatrix a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => hTermBound9 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem card_truncated_encoding_image_le_exp {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) {radius9 : ℝ}
    (hR1 : 1 ≤ radius9) (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9)
    (hKappaMLe2 : (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : IntegralProjectivePoint) (hWitness : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈radius9⌉₊ with hRDef
  set B : ℕ := (m + 1) * 4 ^ m * R with hSumEq17
  have hDataZ : ∀ x α, |gridLiftInt 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := hEntryBound14 x α
    have h2 : radius9 ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|gridLiftInt 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hAbsValueLeB : ∀ x p, |prefixRows v i' (gridLiftInt 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have hSizePos2 : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [hSumEq17]
      nlinarith
    rcases hWitness with rfl | rfl | rfl
    · simp only [prefixRows, rowTransform]
      have := abs_binomialMatrix_le_pow (m := m) (-1) (by norm_num) (fun l => gridLiftInt 𝓔 N x (p.1, l)) R
        (fun j => hDataZ x _) p.2
      push_cast [hSumEq17]; exact this
    · simp only [prefixRows, rowTransform]
      have := abs_binomialMatrix_le_pow (m := m) (-2) (by norm_num) (fun l => gridLiftInt 𝓔 N x (p.1, l)) R
        (fun j => hDataZ x _) p.2
      push_cast [hSumEq17]; exact this
    · simp only [prefixRows, rowTransform, Function.comp]
      exact (hDataZ x _).trans hB1
  set indexSet := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : indexSet => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (hAbsValueLeB x p))
  have hIndexCardLe : Fintype.card indexSet ≤ κ * (m + 1) := by
    simp only [indexSet, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card indexSet := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with hTEq4
  have hHundredLeT : (100 : ℝ) ≤ T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hLogBaseNonneg : 0 ≤ Real.log radius9 := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have hRLeTwiceBase : (R : ℝ) ≤ 2 * radius9 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ radius9)
    linarith
  have hOneLeR : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil radius9; rw [← hRDef, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have hLogTwoBAddOneBound : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log radius9) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * radius9)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [hSumEq17]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have hProductSqBound : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * radius9) := by positivity
    have hLogSixLeFive : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * radius9))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log radius9)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log radius9)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log radius9) := by nlinarith
  have hn : (Fintype.card indexSet : ℝ) ≤ κ * (m + 1) := by exact_mod_cast hIndexCardLe
  have hRangePowCardEqExp : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card indexSet = Real.exp (Fintype.card indexSet * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card indexSet := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card indexSet * Real.log (2 * B + 1)) := hRangePowCardEqExp
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have hLogTwoBAddOneNonneg : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with hKappaCase | hKappaCase
      · have : Fintype.card indexSet = 0 := Nat.eq_zero_of_le_zero (by simpa [hKappaCase] using hIndexCardLe)
        rw [this]; simp; linarith
      · have hOneLeKappa : (1 : ℝ) ≤ κ := by exact_mod_cast hKappaCase
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hKappaLogProductNonneg : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log radius9) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log radius9) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log radius9) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have hSqrtMul2 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add hTPos4]; norm_num
        have hQuarterPowMulEqHalfPow : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hTPos4]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hTPos4.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg hTPos4.le _
        have hQuarterPowNonneg : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hTPos4.le _
        have hHalfPowNonneg : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTPos4.le _
        have hProductSqBound : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log radius9)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 hKappaMLe2 hKappaLogProductNonneg hp0
        have hSmallPowMulLeQuarterPowMul : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 hQuarterPowNonneg
        calc (Fintype.card indexSet : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log radius9)) :=
              mul_le_mul hn hLogTwoBAddOneBound hLogTwoBAddOneNonneg (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log radius9))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← hQuarterPowMulEqHalfPow]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 hHalfPowNonneg
          _ = T := hSqrtMul2

end JetIndex

end ZetaTheory.Bounds5
