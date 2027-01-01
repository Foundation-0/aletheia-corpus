import Ising.Shared.ClosedForms.Onsager.Main
import Ising.Shared.ClosedForms.Onsager.AnalyticDefs
import Ising.Shared.ClosedForms.Onsager.AnalyticUnique
import Ising.Shared.ClosedForms.Onsager.AnalyticLog
import Ising.Shared.ClosedForms.Onsager.AnalyticPressure

/-!
# No Onsager-type integral formula near infinite temperature

The analytic form of `isingPressure_not_onsagerType`: there is no formula
`ψ(K) = c + Σ_i λ_i (2π)^{-m} ∫_{[0, 2π]^m} log P_i(tanh K, e^{iθ}) dθ` valid for all couplings
`K` in a neighbourhood of `0` (infinite temperature), with `P_i` polynomials in the couplings
with Laurent-polynomial coefficients in the angles and `P_i(0, z) = 1`.

The proof expands the torus integrals as convergent power series in `t = tanh K` whose
coefficients are the torus means of the formal logarithms (`onsager_an_hasSum_torusMean_log`),
expands the pressure through `pressure_eq_elementary_add_series_aniso`
(`onsager_an_hasSum_pressureSeries`), and compares coefficients (`onsager_an_coeff_eq_zero`).
The integrands `onsager_character` and `onsager_eval` are defined in `OnsagerAnalyticDefs.lean`.
-/

open MeasureTheory

namespace Ising3D

/-- For `0 < ε` and `|t| < tanh ε` the coupling `artanh t` satisfies `|artanh t| < ε`. -/
theorem onsager_an_abs_artanh_lt {ε t : ℝ} (ht : |t| < Real.tanh ε) :
    |Real.artanh t| < ε := by
  have h1 := Real.tanh_lt_one ε
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have h := Real.artanh_lt_artanh (Real.neg_one_lt_tanh (-ε)) (by linarith)
      (show Real.tanh (-ε) < t by rw [Real.tanh_neg]; exact hl)
    rwa [Real.artanh_tanh] at h
  · have h := Real.artanh_lt_artanh (by linarith) h1 hu
    rwa [Real.artanh_tanh] at h

/-- **No Onsager-type integral formula.** For no number `m` of angles, finite family of
polynomials `P_i` with `P_i(0, z) = 1`, coefficients `λ_i` and constant `c` does the pressure of
the anisotropic nearest-neighbour Ising model on `ℤ³` equal
`c + Σ_i λ_i (2π)^{-m} ∫_{[0,2π]^m} log P_i(tanh K, e^{iθ}) dθ` for all couplings in a
neighbourhood `|K_d| < ε` of infinite temperature. -/
theorem isingPressure_no_onsager_integral :
    ¬ ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
        (P : Fin k → MvPolynomial (Fin 3) (onsager_Angle m)) (ε : ℝ),
      0 < ε ∧ (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧
        ∀ K : Fin 3 → ℝ, (∀ d, |K d| < ε) →
          ((pressure K 0 : ℝ) : ℂ) = c + ∑ i, lam i * ((2 * Real.pi : ℂ) ^ m)⁻¹ *
            ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
              Complex.log (onsager_eval (P i) (fun d ↦ Real.tanh (K d)) θ) := by
  rintro ⟨m, k, c, lam, P, ε, hε, hP, hK⟩
  apply isingPressure_not_onsagerType
  refine ⟨m, k, c, lam, P, hP, ?_⟩
  choose ρ hρ hsum using fun i ↦ onsager_an_hasSum_torusMean_log (P i) (hP i)
  obtain ⟨r, hr, hrle⟩ : ∃ r : ℝ, 0 < r ∧ ∀ i, r ≤ ρ i := by
    rcases isEmpty_or_nonempty (Fin k) with h | h
    · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
      exact ⟨ρ i₀, hρ i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  have htε : 0 < Real.tanh ε := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hε) (Real.cosh_pos ε)
  set F : MvPowerSeries (Fin 3) ℂ :=
    MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i)) with hF
  have key : ∀ t : Fin 3 → ℝ, (∀ d, |t d| < min (min r (1 / 100)) (Real.tanh ε)) →
      HasSum (fun e ↦ MvPowerSeries.coeff e (onsager_pressureSeries - F) *
        ∏ d, (t d : ℂ) ^ e d) 0 := by
    intro t ht
    have ht1 : ∀ d, |t d| < r := fun d ↦
      (ht d).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : ∀ d, |t d| < 1 / 100 := fun d ↦
      (ht d).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht3 : ∀ d, |t d| < Real.tanh ε := fun d ↦ (ht d).trans_le (min_le_right _ _)
    have hmem : ∀ d, t d ∈ Set.Ioo (-1 : ℝ) 1 := fun d ↦ by
      have := abs_lt.mp (ht2 d)
      constructor <;> linarith
    have hEq := hK (fun d ↦ Real.artanh (t d)) fun d ↦ onsager_an_abs_artanh_lt (ht3 d)
    simp only [fun d ↦ Real.tanh_artanh (hmem d)] at hEq
    have hG := onsager_an_hasSum_pressureSeries t ht2
    have hFs : HasSum (fun e ↦ MvPowerSeries.coeff e F * ∏ d, (t d : ℂ) ^ e d)
        (c + ∑ i, lam i * ((2 * Real.pi : ℂ) ^ m)⁻¹ *
          ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
            Complex.log (onsager_eval (P i) (fun d ↦ t d) θ)) := by
      have h := (onsager_an_hasSum_C (n := 3) c fun d ↦ (t d : ℂ)).add
        (hasSum_sum (s := Finset.univ) fun i _ ↦
          (hsum i t fun d ↦ ((ht1 d).trans_le (hrle i)).le).mul_left (lam i))
      convert h using 1
      · funext e
        simp only [hF, map_add, map_sum, map_smul, smul_eq_mul, add_mul, Finset.sum_mul,
          mul_assoc]
      · simp only [mul_assoc]
    rw [← hEq] at hFs
    have h := hG.sub hFs
    rw [sub_self] at h
    refine h.congr_fun fun e ↦ ?_
    rw [map_sub, sub_mul]
  have hcoeff := onsager_an_coeff_eq_zero _ (lt_min (lt_min hr (by norm_num)) htε) key
  ext e
  have h := congrFun hcoeff e
  rw [map_sub, Pi.zero_apply, sub_eq_zero] at h
  exact h

end Ising3D
