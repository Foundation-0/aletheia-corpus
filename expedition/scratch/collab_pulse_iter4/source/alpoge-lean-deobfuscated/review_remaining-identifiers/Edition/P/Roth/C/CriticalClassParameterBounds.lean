/- Reading edition
Bounds houses and norm quotients to control the algebraic data of class forms. In the critical case
of dominant multiplicity six, it gives computable bounds for the parameters of the normal form.
-/

import P.Roth.D.DominantTripleNormalForm
import P.Roth.M.MultiplicitySixEffectiveNegativity
import P.Roth.E.EffectiveAlgebraicDataBound
import P.Roth.E.ExponentialPolynomialClassUniqueness
import P.Roth.C.ClassFormDecompositionProof
import P.Roth.R.RealDominantRootViaCesaro
import P.Roth.C.ComplexDominantRootExistence
import P.Roth.E.ExponentialSumCoefficientUniqueness
import P.Roth.D.DominantModulusEventualDominance

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

section Bounded

variable {K : Type} [Field K]

theorem houseBound_mul {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem houseBound_add {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem houseBound_sub {X Y : ℝ} {x y : K} (hx : IsIntegralWithHouseBound X x)
    (hy : IsIntegralWithHouseBound Y y) : IsIntegralWithHouseBound (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem houseBound_pow {X : ℝ} {x : K} (hx : IsIntegralWithHouseBound X x) (n : ℕ) :
    IsIntegralWithHouseBound (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem norm_div_lower_bound (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : IsIntegralWithHouseBound X x) (hx0 : x ≠ 0)
    (hy : IsIntegralWithHouseBound Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have hNormPos20 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := hNormPos20.trans_le (hy.2 σ)
  have hXInvLe : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (norm_lower_of_houseBound σ hX hx hx0)
  have hYNormLe : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ hNormPos20, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hYNormLe (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := hXInvLe

theorem norm_div_upper_bound (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : IsIntegralWithHouseBound X x) (hy : IsIntegralWithHouseBound Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have hNormPos20 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hYPowPos : 0 < Y ^ d := pow_pos (by linarith) d
  have hXNonneg : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (norm_lower_of_houseBound σ hY hy hy0)
  rw [norm_div, div_le_iff₀ hNormPos20]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hYPowPos.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg hXNonneg hYPowPos.le)

theorem pow_mul_le_pow_succ {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXLeT : X ≤ T) (hYLeT : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX hXLeT d) hYLeT hY (pow_nonneg (hX.trans hXLeT) d)

theorem norm_div_lower_bound_common (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (hPowSumLe : X ≤ T) (hPowLe74 : Y ≤ T)
    (hx : IsIntegralWithHouseBound X x) (hx0 : x ≠ 0) (hy : IsIntegralWithHouseBound Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have hNormPos20 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := hNormPos20.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (pow_mul_le_pow_succ (by linarith) hY.le hPowSumLe hPowLe74 d)).trans
      (norm_div_lower_bound σ hd hX hx hx0 hy hy0)

end Bounded

theorem one_div_succ_pow_le_inv_pow {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem class_form_algebraic_data {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : BoundedRecurrenceData k H a u) {r : ℕ} (hr : r < skolemResiduePeriod k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (hExpForm : ResidueClassExponentialForm u (skolemResiduePeriod k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      IsIntegralWithHouseBound ((algebraicDataBound k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ IsIntegralWithHouseBound ((algebraicDataBound k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, IsIntegralWithHouseBound ((algebraicDataBound k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, hFieldK, iN, σ, -, hDegBound45, -, hRecSpec⟩ :=
    algebraicDataBound_spec k H a u hrec
  obtain ⟨s', β', Q', D, hD0, hDHouseBound, hBetaBound, hQb, hRecRel⟩ := hRecSpec r hr
  have hle : ((algebraicDataBound k H : ℕ) : ℝ) ≤ (algebraicDataBound k H : ℝ) + 1 := by
    linarith
  refine ⟨K, hFieldK, iN, σ, D, hDegBound45, hD0, houseBound_mono hle hDHouseBound, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := exists_matching_class_term exp_poly_coefficients_unique hExpForm hRecRel i
  have hSigmaBeta3 : σ (β' i') = β i := hβ'
  have hQiEq : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', hSigmaBeta3, houseBound_mono hle (hBetaBound i'), fun n =>
    ⟨(Q' i').coeff n, houseBound_mono hle (hQb i' n), ?_⟩⟩
  rw [← hQiEq, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem critical_class_parameter_bounds :
    MultSixNormalFormBounds (fun k H => (algebraicDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (algebraicDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (algebraicDataBound k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (algebraicDataBound k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (algebraicDataBound k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q hScaledEq2 hD hBetaNe hst hLogD
  have hcan := transfer_class_form_bounds exp_poly_coefficients_unique class_form_decomposition_exists
  obtain ⟨-, hq, hCanon⟩ := hcan k H a' u hrec r hr s β Q hScaledEq2
  have hs : 0 < s := (pos_card_and_radius_of_mult_six hScaledEq2.2.1 hD).1
  obtain ⟨i₀, hi₀, hi0Spec⟩ := real_dominant_root_exists_holds k H a' u hrec r hr s β Q hScaledEq2 hs hLogD
  obtain ⟨he, j, hj, hjSpec, hjSpec5⟩ :=
    complex_dominant_root_exists_holds hcan k H a' u hrec r hr s β Q hScaledEq2 hs hst hLogD
  obtain ⟨j', -, hQConj, hQiZeroConj, hb1, hA, hLamBound, hlr, hFormula⟩ :=
    critical_class_normal_form hScaledEq2.1 hq hCanon hi₀ hi0Spec hj hjSpec hjSpec5 he hD hBetaNe hst hLogD
  obtain ⟨K, hNumberField2, iN, σ, D, hDegBound45, hD0, hDegBound46, hQEq⟩ := class_form_algebraic_data hrec hr hScaledEq2
  set M : ℝ := (algebraicDataBound k H : ℝ) + 1 with hMDef
  have hM : 1 ≤ M := by
    rw [hMDef]
    linarith [(Nat.cast_nonneg (algebraicDataBound k H) : (0 : ℝ) ≤ _)]
  have hMPos : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := hQEq i₀
  obtain ⟨t, ht, htBound, hct⟩ := hQEq j
  obtain ⟨-, -, -, hWeightLeFour⟩ := hQEq j'
  obtain ⟨a1, ha1Mem, ha1Eq⟩ := hcp 1
  obtain ⟨a0, ha0Mem, ha0⟩ := hcp 0
  obtain ⟨x1, hx1Mem, hx1⟩ := hct 1
  obtain ⟨x0, hx0Mem4, hx0⟩ := hct 0
  obtain ⟨y1, hy1Mem2, hy1⟩ := hWeightLeFour 1
  obtain ⟨y0, hy0Mem, hy0⟩ := hWeightLeFour 0
  have hSigmaDNe : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => hScaledEq2.2.1 i₀ (by rw [← hp, h, map_zero])
  have hSigmaPNe : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have hConjCoeff1 : starRingEnd ℂ ((Q j).coeff 1) = σ y1 / σ D := by rw [← hy1, hQConj, coeff_map]
  have hConjCoeff0 : starRingEnd ℂ ((Q j).coeff 0) = σ y0 / σ D := by rw [← hy0, hQConj, coeff_map]
  have hCoeffReal : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) hQiZeroConj
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with hADef
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with hzDef
  set c : ℂ := (Q j).coeff 0 * z with hcDef11
  obtain ⟨hNormOne, hAPos, hSign, hKey⟩ := hFormula A z c rfl rfl rfl
  have hAEq : (A : ℂ) = σ a1 / σ D := by
    rw [← ha1Eq]
    exact Complex.ext (by simp [hADef]) (by simp [hCoeffReal 1])
  have ha1Ne : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at hAEq
    exact hAPos.ne' (Complex.ofReal_eq_zero.mp hAEq)
  have hSigmaA1Ne : σ a1 ≠ 0 := (map_ne_zero σ).mpr ha1Ne
  have hx1Ne : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have hCoeffOneLe : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact norm_div_upper_bound σ hDegBound45 hM hx1Mem hDegBound46 hD0
  have hCoeffZeroLe : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact norm_div_upper_bound σ hDegBound45 hM hx0Mem4 hDegBound46 hD0
  have hNormCEq : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [hcDef11, norm_mul, hNormOne, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos hMPos _
  refine ⟨β j / (dominantModulus2 β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, hLamBound, hNormOne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKey⟩
  ·
    push_cast
    rw [← hMDef]
    have hCoeffOneGe : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact norm_div_lower_bound_common σ hDegBound45 hM le_rfl le_rfl hx1Mem hx1Ne hDegBound46 hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := hCoeffOneGe
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← hMDef, hA]
    linarith
  · push_cast
    rw [← hMDef]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [hNormCEq]; linarith
  · push_cast
    rw [← hMDef]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [hNormCEq]; linarith
  ·
    intro q hq
    push_cast
    rw [← hMDef]
    have hlq : (β j / (dominantModulus2 β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ hSigmaPNe)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have hPowSumLe : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have hPowLe74 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ hMPos.le (by linarith) q
    have hb := norm_div_lower_bound_common σ hDegBound45 (by linarith) hPowSumLe hPowLe74
      (houseBound_sub (houseBound_pow htBound q) (houseBound_pow hpb q))
      htp (houseBound_pow hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (one_div_succ_pow_le_inv_pow (pow_pos (by linarith) _) q).trans hb
  ·
    intro m hmBound
    push_cast
    rw [← hMDef]
    have hlm : (β j / (dominantModulus2 β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (y1 + y1) * p ^ m) / σ (p ^ m * a1) := by
      rw [hzDef, hConjCoeff1, hAEq, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (y1 + y1) * p ^ m ≠ 0 := fun h => hmBound (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have hMPowGe : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have hPowSumLe : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos hMPos m) hMPos).le]
    have hPowLe74 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ hMPos.le (by linarith) _
    have hb := norm_div_lower_bound_common σ hDegBound45 (by nlinarith) hPowSumLe hPowLe74
      (houseBound_add
        (houseBound_mul (houseBound_pow htBound m) ha1Mem)
        (houseBound_mul (houseBound_add hy1Mem2 hy1Mem2)
          (houseBound_pow hpb m)))
      hnum (houseBound_mul (houseBound_pow hpb m) ha1Mem)
      (mul_ne_zero (pow_ne_zero m hp0) ha1Ne)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (one_div_succ_pow_le_inv_pow (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases hSign with hneg | hZeroTerm
    · left
      push_cast
      rw [← hMDef]
      have hReCast : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [hCoeffReal 0])
      have hConjZ : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [hzDef]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * y1 + x0 * y1) + (y0 * x1 + y0 * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [hReCast]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [hcDef11, map_mul]
          _ = σ (a0 * a1 - ((x0 * y1 + x0 * y1) + (y0 * x1 + y0 * x1))) / σ (D * a1) := by
              rw [hConjZ, hzDef, hConjCoeff1, hConjCoeff0, ha0, hx0, hx1, hAEq]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have hCombNe : a0 * a1 - ((x0 * y1 + x0 * y1) + (y0 * x1 + y0 * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have hPowSumLe : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have hPowLe74 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := norm_div_lower_bound_common σ hDegBound45 (by nlinarith) hPowSumLe hPowLe74
        (houseBound_sub (houseBound_mul ha0Mem ha1Mem)
          (houseBound_add
            (houseBound_add (houseBound_mul hx0Mem4 hy1Mem2)
              (houseBound_mul hx0Mem4 hy1Mem2))
            (houseBound_add (houseBound_mul hy0Mem hx1Mem)
              (houseBound_mul hy0Mem hx1Mem))))
        hCombNe (houseBound_mul hDegBound46 ha1Mem) (mul_ne_zero hD0 ha1Ne)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr hZeroTerm

theorem critical_class_parameters_computable : HasComputableMultSixBounds := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec_nat_pow4.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => algebraicDataBound p.1 p.2 + 1 :=
    add algebraicDataBound_computable (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (primrec_factorial.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (algebraicDataBound p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (algebraicDataBound p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (algebraicDataBound p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (algebraicDataBound p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (algebraicDataBound k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (algebraicDataBound k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (algebraicDataBound k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (algebraicDataBound k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (algebraicDataBound k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    critical_class_parameter_bounds⟩

end ArithmeticCore.Roth2.Positivity2
