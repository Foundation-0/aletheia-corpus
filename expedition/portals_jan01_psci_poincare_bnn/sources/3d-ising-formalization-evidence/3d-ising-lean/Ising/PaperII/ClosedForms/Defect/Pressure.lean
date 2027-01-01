import Ising.PaperII.ClosedForms.Defect.Defect
import Ising.PaperII.ClosedForms.Defect.Type

/-!
# Stage NoGoF: the restricted criterion applied to the pressure series itself

The restricted criterion `noGoC_criterion` / `noGoC_criterion_integral` is about a series
written as `c₀ + F₀` with a complex constant `c₀` and a rational series `F₀`. The isotropic
pressure series has this form, `ψ = ln 2 + F₀` with `F₀ = artMerPQ`
(`noGoF_isoPressure_eq_toFin`), and `F₀` is determined by `ψ` up to its constant term.

* `noGoF_pressure_criterion`: for EVERY way of writing the pressure series as `c₀ + F₀`, the
  conclusions of `noGoC_criterion` and of `noGoC_criterion_integral` hold, with no hypothesis
  on Onsager type. Proof: by the decomposition of stage NoGoD, `c₀ + (F₀ - F_int)` is of
  Onsager type with integer symbols, so the criterion itself gives the conclusion for
  `F₀ - F_int`; and the defect of `F_int` is automatic modulo every power of two (stage NoGoE).
* `noGoF_elem_defect_mem`: the defect of the elementary series `∑_{n ≥ 2 even} (3/n) zⁿ` is
  `2`-integral (its coefficients are `0` or `-3/j` with `j` odd).
* `noGoF_pressure_defect_autoMod`: the defect of the rational pressure series `artMerPQ` is
  `2`-integral and `2`-automatic modulo every power of two.

So the criterion, applied to the pressure series in any admissible form, yields nothing: its
conclusion is true whether or not the pressure series is of Onsager type. This file does not
assert or deny that it is.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The conclusions of the restricted criterion hold for the pressure series, however it is
written.** If the isotropic pressure series is `c₀ + F₀` with `F₀` a rational series, then some
`2^e` times the Frobenius defect of `F₀` is `2`-integral and `2`-automatic modulo every power of
two (the conclusion of `noGoC_criterion`), and if the defect of `F₀` is `2`-integral then it is
itself `2`-automatic modulo every power of two (the conclusion of
`noGoC_criterion_integral`). No hypothesis on Onsager type is made. -/
theorem noGoF_pressure_criterion (F₀ : PowerSeries ℚ) (c₀ : ℂ)
    (h : onsager_isoPressureSeries = MvPowerSeries.C c₀ + noGoC_toFin F₀) :
    (∃ e : ℕ, noGoC_AutoMod fun n ↦ 2 ^ e * PowerSeries.coeff n (noGoC_defect F₀)) ∧
    ((∀ n, PowerSeries.coeff n (noGoC_defect F₀) ∈ noGoC_Z2) →
      noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect F₀)) := by
  have hE : noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin (F₀ - noGoD_Fint)) := by
    have h1 : MvPowerSeries.C c₀ + noGoC_toFin (F₀ - noGoD_Fint) =
        MvPowerSeries.C (Real.log 2 : ℂ) +
          (-(3 / 2 : ℂ)) • (PowerSeries.log ℂ).subst
            (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
          (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) := by
      rw [noGoC_toFin_sub, ← add_sub_assoc, ← h, noGoD_iso_decomposition, add_sub_cancel_right,
        sub_eq_add_neg, ← neg_smul]
    rw [h1, noGoC_int_add_elem_iff]
    exact noGoF_pfPart_onsagerInt
  obtain ⟨e, he⟩ := noGoC_criterion _ c₀ hE
  have h2 : (2 : ℚ) ^ e ∈ noGoC_Z2 := pow_mem (by exact_mod_cast noGoC_intCast_mem_Z2 2) e
  have hsum : noGoC_AutoMod fun n ↦ 2 ^ e * PowerSeries.coeff n (noGoC_defect F₀) := by
    have h3 := noGoC_autoMod_add he
      (noGoC_autoMod_smul (2 ^ e) h2 (noGoC_autoMod_defect noGoE_Fint_autoMod))
    have h4 : (fun n ↦ (2 : ℚ) ^ e * PowerSeries.coeff n (noGoC_defect F₀)) = fun n ↦
        2 ^ e * PowerSeries.coeff n (noGoC_defect (F₀ - noGoD_Fint)) +
          2 ^ e * PowerSeries.coeff n (noGoC_defect noGoD_Fint) := by
      funext n
      rw [← mul_add, ← map_add, ← noGoC_defect_add, sub_add_cancel]
    rw [h4]
    exact h3
  exact ⟨⟨e, hsum⟩, fun hint ↦ noGoC_autoMod_of_two_pow_mul e hint hsum⟩

/-- The Frobenius defect of the elementary series `∑_{n ≥ 2 even} (3/n) zⁿ = -(3/2) log(1 - z²)`
is `2`-integral: its coefficient of `z^{2j}` is `-3/j` for odd `j`, and all other coefficients
vanish. -/
theorem noGoF_elem_defect_mem (n : ℕ) :
    PowerSeries.coeff n (noGoC_defect
      (PowerSeries.mk fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0)) ∈ noGoC_Z2 := by
  rw [noGoC_coeff_defect, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h2 : 2 ∣ n
  · obtain ⟨j, rfl⟩ := h2
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left j two_pos]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      have he : (2 * j ≠ 0 ∧ Even (2 * j)) := ⟨by omega, even_two_mul j⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
      by_cases hje : Even j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨hj.ne', hje⟩ : j ≠ 0 ∧ Even j))]
        have h0 : (3 / (j : ℚ)) - 2 * (3 / ((2 * j : ℕ) : ℚ)) = 0 := by
          push_cast
          field_simp
          ring
        rw [h0]
        exact zero_mem _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h : j ≠ 0 ∧ Even j ↦ hje h.2)]
        have h0 : (0 : ℚ) - 2 * (3 / ((2 * j : ℕ) : ℚ)) = ((-3 : ℤ) : ℚ) / j := by
          push_cast
          field_simp
          ring
        rw [h0]
        exact noGoC_div_mem_Z2 (-3) (Nat.not_even_iff_odd.mp hje)
  · have hne : ¬ (n ≠ 0 ∧ Even n) := fun h ↦ h2 (even_iff_two_dvd.mp h.2)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false hne)]
    simp

/-- **The Frobenius-defect test passes for the pressure series itself.** With
`ψ = ln 2 + F₀`, `F₀ = artMerPQ` (`noGoF_isoPressure_eq_toFin`), the defect
`F₀(z²) - 2 F₀(z)` is `2`-integral and `2`-automatic modulo every power of two. -/
theorem noGoF_pressure_defect_autoMod :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect artMerPQ) :=
  (noGoF_pressure_criterion artMerPQ _ noGoF_isoPressure_eq_toFin).2 fun n ↦ by
    rw [noGoF_PQ_eq, noGoC_defect_add, map_add]
    exact add_mem (noGoF_elem_defect_mem n) (noGoC_mem_Z2_of_twoDvd (noGoF_defect_two n))

end Ising3D
