/- Reading edition
Proves nonnegativity and a strict shifted inequality for the binomial upper tail and
constructs factor system parameters for binomial admissible exponents.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

private theorem binomial_upper_tail_nonneg (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ binomialUpperTail n s := by
  unfold binomialUpperTail
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem binomial_tail_strict_bound (hC : BinomialUpperTailScaling) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * binomialUpperTail n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (hEtaPos21 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomialUpperTail n s < 1 := by
  have hKappaPos : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have hInvKappaNonneg : 0 ≤ 1 / κ := (one_div_pos.mpr hKappaPos).le
  have hκs : 0 ≤ κ * s := mul_nonneg hKappaPos.le hs0
  have hI0 : 0 ≤ binomialUpperTail n (1 / κ) := binomial_upper_tail_nonneg n hInvKappaNonneg (by linarith)
  have hcvx : binomialUpperTail n ((κ * s) * (1 / κ)) ≤ (κ * s) * binomialUpperTail n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) hInvKappaNonneg hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s hKappaPos.ne'
  rw [hss] at hcvx
  have hScaledTailLe : (d : ℝ) * binomialUpperTail n s ≤ 1 - η := by
    calc (d : ℝ) * binomialUpperTail n s ≤ d * ((κ * s) * binomialUpperTail n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * binomialUpperTail n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have hFourDivEPos : 0 < 4 / e := div_pos (by norm_num) he
  have hFactorPowPos : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hPowLeExp2 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n hFourDivEPos.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hEtaPos21.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * binomialUpperTail n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * binomialUpperTail n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left hScaledTailLe hFactorPowPos.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt hFactorPowPos
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right hPowLeExp2 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem binomial_factor_parameter_selection : binomialFactorParameterSelection := by
  intro hC n d t hn hd κ hκ hβ
  obtain ⟨hTwoLeKappa, hTailBound⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hBetaDef
  set e : ℕ := rothBaseParameter n d t with he
  set K : ℕ := rothDegreeCorrection n d t with hK
  set h : ℕ := hTwoBound n d t with hh
  set r : ℕ := factorGroupingRadius n d t with hr
  set k : ℕ := truncatedAuxDegreeBound n d t with hk
  have heDef : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hKDef : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHDef : h = certificateDegreeBound (2 * (n - 1)) e + K + 4 * n := rfl
  have hAuxDef : rothIndexBound n d t = 6 * h + e + 8 * (d + 2) := rfl
  have hRDef : r = 2 * n * (d + 1) * (t + 1) := rfl
  have hkDef : k = (r ^ 2 + 1) * (rothIndexBound n d t + (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have hMulLe2 : (r ^ 2 + 1) * rothIndexBound n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show rothIndexBound n d t ≤ rothIndexBound n d t + (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 + 1 by omega)
    omega
  have hAuxLe : rothIndexBound n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hMulLe2
  have hrGe : 2 ≤ r := by
    rw [hRDef]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have hDSqScaledLeE : 64 * d ^ 2 ≤ e := by
    rw [heDef]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hNineLeDSq : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hFourLeE : 4 ≤ e := by omega
  have hCubeLe : (2 * d) ^ 3 ≤ K := by
    have hEightDLe : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hEightDLe
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hDSqScaledLeE)
      _ = K := hKDef.symm
  have htCastNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htAddOnePos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hBetaPos : 0 < β := by rw [hBetaDef]; positivity
  have hBetaLeOne : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have hnGe : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hdGe : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hKappaPos : 0 < κ := by linarith
  have hKappaAddBetaLeD : κ + β ≤ d := by linarith
  have hKappaLe : κ ≤ d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [heDef]; push_cast; ring
  have heCastPos : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hFourLeE
    linarith
  have hEPos : (0 : ℝ) < (e : ℝ) + 4 := by linarith
  have hBetaMulE : β * e = 32 * n * d ^ 2 := by
    rw [heR, hBetaDef, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self htAddOnePos.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [hRDef]; push_cast; ring
  have hBetaR : β * r = 2 * n * (d + 1) := by
    rw [hrR, hBetaDef, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self htAddOnePos.ne', mul_one]
  set η : ℝ := β / (4 * κ) with hEtaDef
  have hFourKappaEtaEq : 4 * κ * η = β := by
    rw [hEtaDef, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hKappaPos).ne'
  have hEtaPos21 : 0 < η := div_pos hBetaPos (by linarith)
  have hEtaLe2 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hTwoLeKappa hEtaPos21.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg hBetaPos.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with hxDef
  have hKappaX : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [hxDef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hKappaPos.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hEPos.le) hKappaPos.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have hMulLe : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [hBetaMulE]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq hEPos.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hKappaX
  have hSumLe : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hMulLe hKappaPos
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans hSumLe (mul_le_mul_of_nonneg_right hKappaAddBetaLeD hx0)
  have hSixteenNLeX : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with hNSpec
  have hNLe : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxLt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hFourNAddTwoLe : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with hNuDef
  set t₀ : ℕ := N + 2 - 4 * n with ht0Def
  have hNuAddTwo : ν + 2 = N := by omega
  have ht0Sum : t₀ + 4 * n = N + 2 := by omega
  have hNuAddTwoReal : (ν : ℝ) + 2 = N := by exact_mod_cast hNuAddTwo
  have ht0SumReal : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast ht0Sum
  have hKappaMulLe : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left hNLe hKappaPos.le
  have hTwoNLe : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right hTwoLeKappa (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg hEtaPos21.le hEPos.le]
  have hTwoNLe2 : 2 * N ≤ e + 4 := by exact_mod_cast hTwoNLe
  have htZeroLeE : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d htZeroLeE
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKDef.symm
  have hEightDAddTwoLeK : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkCastPos : (0 : ℝ) < k := by linarith
  have hRatioLeOne : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkCastPos]
    linarith
  have hEightNDivLe : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ heCastPos]
    have hKappaEtaEq : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * hFourKappaEtaEq + (1 / 4 : ℝ) * hBetaMulE
    have hdLeSq : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [hKappaEtaEq]
      linarith [mul_le_mul_of_nonneg_right (le_trans hKappaLe hdLeSq) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this hKappaPos
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [hNuAddTwoReal, mul_div_assoc', div_le_iff₀ hEPos]
    linarith
  have hApplied := binomial_tail_strict_bound hC (d := d) (by omega) hTwoLeKappa hTailBound heCastPos hEightNDivLe hEtaPos21
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, hApplied⟩
  · unfold factorParameterConditions
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ rothIndexBound n d t by omega)) hMulLe2,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), hrGe, hBetaPos, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have hScaledLe : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hKappaAddBetaLeD (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right hnGe (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold BinaryCertificateParameters
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end ArithmeticCore.Roth2
