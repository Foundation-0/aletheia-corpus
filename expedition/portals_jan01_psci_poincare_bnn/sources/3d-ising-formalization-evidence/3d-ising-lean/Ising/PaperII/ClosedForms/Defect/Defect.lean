import Ising.PaperII.ClosedForms.Frobenius.Main
import Ising.PaperII.ClosedForms.Decomposition.Main
import Ising.PaperII.ClosedForms.Automaticity.Main
import Ising.Shared.Arithmetic.Integrality.DworkLog
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# Stage NoGoF: the Frobenius defect of the cubic-lattice series

`F₃ = cubAB_F3` is the isotropic zero-field even-subgraph series of the cubic lattice in
`z = tanh K`, and the Frobenius defect of a series in one variable is
`noGoC_defect F = F(z²) - 2 F(z)`. With `F₃ = F_pf + F_int` (stage NoGoD):

* `noGoF_Fpf_defect`: the defect of the Pfaffian part `F_pf = ½ TM log det 𝒜` is `2`-integral
  and `2`-automatic modulo every power of two (`noGoC_defect_single` at the integer symbol
  `det 𝒜`, whose torus mean is `2 F_pf`; then exact division by two);
* `noGoF_defect_autoMod`: the same for the defect of `F₃` (the defect is additive, and the
  defect of the interacting part is automatic because `F_int` is, stage NoGoE);
* `noGoF_defect_two`: the defect of `F₃` lies in `2 ℤ_(2)⟦z⟧` (Dwork's congruence at `p = 2`
  for the integral series `exp p`, transported along `F₃(z) = p(z²)`);
* `noGoF_half_defect_autoMod`: hence half the defect is `2`-integral and `2`-automatic modulo
  every power of two;
* `noGoF_defect_E`, `noGoF_X_autoMod`, `noGoF_mod_four`: in terms of the Euler coefficients
  `E_n = [zⁿ] z F₃'`, the defect is `Y_m = 2 (E_{m/2} - E_m) / m` (with `E_{m/2} := 0` for odd
  `m`); the sequence `X_m = (E_{m/2} - E_m) / m` is `2`-integral and `2`-automatic modulo every
  power of two, in particular modulo two.

Only the existence of finite `2`-kernels is proved; no automaton is constructed and no
coefficient is evaluated.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The defect of the Pfaffian part -/

/-- The defect of the Pfaffian part `F_pf = ½ TM log det 𝒜` is `2`-integral and automatic
modulo every power of two: the defect of `TM log det 𝒜 = 2 F_pf` lies in `2 ℤ_(2)⟦z⟧` and is
automatic modulo every power of two (`noGoC_defect_single` for the integer symbol `det 𝒜`),
and it is divided exactly by two (`noGoC_defect_half`). -/
theorem noGoF_Fpf_defect :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect noGoD_Fpf) :=
  noGoC_defect_half noGoD_P noGoD_P_constantCoeff noGoD_P_intSym noGoD_Fpf noGoD_torusMean_log

/-! ### The test passes -/

/-- **The Frobenius-defect test passes.** The Frobenius defect `F₃(z²) - 2 F₃(z)` of the
isotropic zero-field series is `2`-integral and `2`-automatic modulo every power of two: the
restricted criterion `noGoC_criterion_integral` excludes nothing for the cubic lattice. -/
theorem noGoF_defect_autoMod :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3) := by
  have h := noGoC_autoMod_add noGoF_Fpf_defect (noGoC_autoMod_defect noGoE_Fint_autoMod)
  simpa only [noGoD_F3_eq, noGoC_defect_add, map_add] using h

/-! ### The defect lies in `2 ℤ_(2)⟦z⟧` -/

/-- Dwork's congruence at `p = 2` in the language of the defect: if `Δ(0) = 0` and `exp Δ` has
integer coefficients, then the Frobenius defect of `Δ` lies in `2 ℤ_(2)⟦z⟧`. -/
theorem noGoF_dwork_defect {Δ : PowerSeries ℚ} (h₀ : PowerSeries.constantCoeff Δ = 0)
    (hint : ∃ E : PowerSeries ℤ,
      (PowerSeries.exp ℚ).subst Δ = PowerSeries.map (Int.castRingHom ℚ) E) (n : ℕ) :
    noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect Δ)) := by
  obtain ⟨E, hE⟩ := hint
  have h := coeff_sub_coeff_expand_div_mem_pLocal (Δ := Δ) h₀ ⟨E, hE.symm⟩ Nat.prime_two
    (Finsupp.single () n)
  have h2 : PowerSeries.coeff n (noGoC_defect Δ) / 2 =
      -(PowerSeries.coeff n Δ - PowerSeries.coeff n (PowerSeries.expand 2 two_ne_zero Δ) / 2) := by
    rw [noGoC_defect, map_sub, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  rw [noGoC_TwoDvd, h2]
  exact neg_mem h

/-- The defect of `F₃(z) = p(z²)` is the defect of `p` at `z²`, coefficientwise. -/
theorem noGoF_coeff_defect_F3 (n : ℕ) :
    PowerSeries.coeff n (noGoC_defect cubAB_F3) =
      if 2 ∣ n then PowerSeries.coeff (n / 2) (noGoC_defect isotropicSeries) else 0 := by
  rw [noGoC_coeff_defect, cubAB_coeff_F3, cubAB_coeff_F3]
  by_cases h : 2 ∣ n
  · simp only [h, ↓reduceIte, noGoC_coeff_defect]
  · simp only [h, ↓reduceIte, mul_zero, sub_zero]

/-- The defect lies in `2 ℤ_(2)⟦z⟧`: Dwork's congruence `coeff_sub_coeff_expand_div_mem_pLocal`
(`DworkLog.lean`) applied to `exp_isotropicSeries_integral`. -/
theorem noGoF_defect_two (n : ℕ) :
    noGoC_TwoDvd (PowerSeries.coeff n (noGoC_defect cubAB_F3)) := by
  rw [noGoF_coeff_defect_F3]
  split_ifs
  · obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
    exact noGoF_dwork_defect constantCoeff_isotropicSeries ⟨E, hE⟩ _
  · rw [noGoC_TwoDvd, zero_div]
    exact zero_mem _

/-- **Half the defect is automatic modulo every power of two**: the sequence
`n ↦ ½ [zⁿ] (F₃(z²) - 2 F₃(z))` is `2`-integral and `2`-automatic modulo every `2^k`. -/
theorem noGoF_half_defect_autoMod :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3) / 2 := by
  refine noGoC_autoMod_of_two_pow_mul 1 noGoF_defect_two ?_
  have h := noGoF_defect_autoMod
  have h2 : (fun n ↦ (2 : ℚ) ^ 1 * (PowerSeries.coeff n (noGoC_defect cubAB_F3) / 2)) =
      fun n ↦ PowerSeries.coeff n (noGoC_defect cubAB_F3) := by
    funext n
    rw [pow_one, mul_div_cancel₀ _ two_ne_zero]
  rw [h2]
  exact h

/-! ### The defect in terms of the Euler coefficients -/

/-- `E_n = n [zⁿ] F₃`. -/
theorem noGoF_E_eq (n : ℕ) : cubAB_E n = n * PowerSeries.coeff n cubAB_F3 := by
  cases n with
  | zero => rw [cubAB_E_zero, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [cubAB_E_succ, cubAB_h_eq]
    push_cast
    ring

/-- The defect in terms of the Euler coefficients: `Y_m = 2 (E_{m/2} - E_m) / m`. -/
theorem noGoF_defect_E (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.coeff m (noGoC_defect cubAB_F3) =
      2 * ((if 2 ∣ m then cubAB_E (m / 2) else 0) - cubAB_E m) / m := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [noGoC_coeff_defect, noGoF_E_eq, noGoF_E_eq]
  by_cases h : 2 ∣ m
  · obtain ⟨j, rfl⟩ := h
    have hj : (j : ℚ) ≠ 0 := by
      rintro h0
      exact hm (by rw [Nat.cast_eq_zero.mp h0])
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left j two_pos]
    push_cast
    field_simp
  · simp only [h, ↓reduceIte]
    field_simp
    ring

/-- The sequence `X_m = (E_{m/2} - E_m) / m` is half the defect (also at `m = 0`, where both
sides are `0`). -/
theorem noGoF_X_eq (m : ℕ) :
    ((if 2 ∣ m then cubAB_E (m / 2) else 0) - cubAB_E m) / m =
      PowerSeries.coeff m (noGoC_defect cubAB_F3) / 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, div_zero, noGoC_coeff_defect]
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAB_constantCoeff_F3]
    norm_num
  · have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [noGoF_defect_E m hm.ne']
    field_simp

/-- The sequence `X_m = (E_{m/2} - E_m) / m` is `2`-integral and `2`-automatic modulo every power
of two (so the residue in `noGoF_mod_four` is the residue of a number of `ℤ_(2)`). -/
theorem noGoF_X_autoMod :
    noGoC_AutoMod fun m : ℕ ↦ ((if 2 ∣ m then cubAB_E (m / 2) else 0) - cubAB_E m) / m := by
  simpa only [noGoF_X_eq] using noGoF_half_defect_autoMod

/-- The probe's first case: `X_m = (E_{m/2} - E_m)/m mod 2` is `2`-automatic. -/
theorem noGoF_mod_four :
    cubAL_IsAuto (cubAL_ofSeq fun m : ℕ ↦
      noGoC_res 1 (((if 2 ∣ m then cubAB_E (m / 2) else 0) - cubAB_E m) / m)) :=
  noGoF_X_autoMod.2 1

end Ising3D
