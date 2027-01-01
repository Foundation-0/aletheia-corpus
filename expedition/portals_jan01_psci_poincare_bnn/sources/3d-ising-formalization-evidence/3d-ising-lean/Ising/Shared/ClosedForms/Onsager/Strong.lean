import Ising.Shared.ClosedForms.Onsager.ViaADE
import Ising.Shared.ClosedForms.Onsager.ViaRay
import Ising.Shared.ClosedForms.Onsager.Analytic
import Ising.Shared.ClosedForms.Onsager.StrongUnique

/-!
# Three strengthenings of the no-Onsager-formula theorems

* `isingPressure_not_onsagerType_plane`: the restriction `ψ(t_0, t_1, t_1)` of the pressure
  series to the plane `K₂ = K₃` of equal transverse couplings is not of Onsager type in the two
  remaining couplings. This is what the proof of `onsager_notType_viaADE` shows. It implies
  `isingPressure_not_onsagerType`, because `OnsagerType` is stable under the substitution
  `t_2 ↦ t_1` (`onsager_type_subst`); see `onsager_st_not_onsagerType_of_plane`.
* `isingPressure_not_onsagerType_ray`: for every `c ∈ ℂ` transcendental over `ℚ`, the
  restriction `ψ(t, c t, c t)` to the ray `t_1 = t_2 = c t_0` is not of Onsager type in the one
  remaining coupling. This is what the proof of `onsager_notType_viaRay` shows, with `c²`
  transcendental because `c` is.
* `isingPressure_no_onsager_integral_ferro`: the analytic theorem
  `isingPressure_no_onsager_integral` with the formula assumed only for ferromagnetic couplings
  `0 < K_d < ε` near infinite temperature. Both sides are convergent power series in
  `t = tanh K` on a small box, their difference vanishes on the positive part `(0, r)^3` of the
  box, and so all its coefficients vanish (`onsager_st_coeff_eq_zero_pos`).
-/

namespace Ising3D

open MvPowerSeries

/-- **No Onsager-type formula on the plane `K₂ = K₃`.** The high-temperature expansion of the
pressure of the nearest-neighbour Ising model on `ℤ³` restricted to equal transverse couplings,
`ψ(t_0, t_1, t_1)` as a power series in the two couplings `t_d = tanh K_d`, is not of Onsager
type. Since `OnsagerType` is stable under substitutions (`onsager_type_subst`), this implies
`isingPressure_not_onsagerType` (`onsager_st_not_onsagerType_of_plane`). -/
theorem isingPressure_not_onsagerType_plane :
    ¬ OnsagerType (MvPowerSeries.subst
      (fun j ↦ (MvPowerSeries.X (![0, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
      onsager_pressureSeries) := by
  intro h
  have h0 : OnsagerType (subst (fun j ↦ (fun _ : Fin 3 ↦ (1 : ℂ)) j •
      (X ((![0, 1, 1] : Fin 3 → Fin 2) j) : MvPowerSeries (Fin 2) ℂ))
      onsager_pressureSeries) := by
    simpa only [one_smul] using h
  have h1 := onsager_gl_type_reduce (![0, 1, 1] : Fin 3 → Fin 2) (fun _ ↦ 1) h0
  have h2 : OnsagerType (onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) := by
    rw [onsager_gl_sq_equalTransverse]
    simpa using h1
  exact equalTransverse_no_ADE (onsager_satisfiesADE₂_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h2)))

/-- The plane theorem implies the three-coupling theorem: if `ψ(t_0, t_1, t_2)` were of Onsager
type, then so would be its restriction `ψ(t_0, t_1, t_1)` to the plane `K₂ = K₃`
(`onsager_type_subst`), contradicting `isingPressure_not_onsagerType_plane`. -/
theorem onsager_st_not_onsagerType_of_plane : ¬ OnsagerType onsager_pressureSeries := by
  intro h
  apply isingPressure_not_onsagerType_plane
  simpa only [one_smul] using
    onsager_type_subst (![0, 1, 1] : Fin 3 → Fin 2) (fun _ ↦ (1 : ℂ)) h

/-- **No Onsager-type formula on a ray.** For every complex number `c` transcendental over `ℚ`,
the high-temperature expansion of the pressure of the nearest-neighbour Ising model on `ℤ³`
restricted to the ray `t_1 = t_2 = c t_0`, `ψ(t, c t, c t)` as a power series in the single
coupling `t = t_0`, is not of Onsager type. -/
theorem isingPressure_not_onsagerType_ray (c : ℂ) (hc : Transcendental ℚ c) :
    ¬ OnsagerType (MvPowerSeries.subst
      (![X 0, c • X 0, c • X 0] : Fin 3 → MvPowerSeries (Fin 1) ℂ) onsager_pressureSeries) := by
  intro h
  have hc2 : Transcendental ℚ (c ^ 2) := hc.pow two_pos
  have hsub : (![X 0, c • X 0, c • X 0] : Fin 3 → MvPowerSeries (Fin 1) ℂ) =
      fun j ↦ ![1, c, c] j • (X ((fun _ : Fin 3 ↦ (0 : Fin 1)) j) : MvPowerSeries (Fin 1) ℂ) := by
    funext j
    fin_cases j <;> simp
  rw [hsub] at h
  have h1 := onsager_gl_type_reduce (fun _ : Fin 3 ↦ (0 : Fin 1)) ![1, c, c] h
  have h2 : OnsagerType (onsager_sq (onsager_gl_rayFin (c ^ 2))) := by
    rw [onsager_gl_sq_rayFin]
    exact h1
  have h3 := onsager_satisfiesADE_of_eulerAnnihilated
    (onsager_eulerAnnihilated_of_sq (onsager_eulerAnnihilated_of_type (by norm_num) h2))
  rw [onsager_gl_rename_rayFin] at h3
  exact raySeries_no_ADE (c ^ 2) hc2 h3

/-- **No Onsager-type integral formula for ferromagnetic couplings.** For no number `m` of
angles, finite family of polynomials `P_i` with `P_i(0, z) = 1`, coefficients `λ_i` and constant
`c` does the pressure of the anisotropic nearest-neighbour Ising model on `ℤ³` equal
`c + Σ_i λ_i (2π)^{-m} ∫_{[0,2π]^m} log P_i(tanh K, e^{iθ}) dθ` for all ferromagnetic couplings
`0 < K_d < ε` near infinite temperature. -/
theorem isingPressure_no_onsager_integral_ferro :
    ¬ ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
        (P : Fin k → MvPolynomial (Fin 3) (onsager_Angle m)) (ε : ℝ),
      0 < ε ∧ (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧
        ∀ K : Fin 3 → ℝ, (∀ d, 0 < K d ∧ K d < ε) →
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
  have key : ∀ t : Fin 3 → ℝ, (∀ d, 0 < t d ∧ t d < min (min r (1 / 100)) (Real.tanh ε)) →
      HasSum (fun e ↦ MvPowerSeries.coeff e (onsager_pressureSeries - F) *
        ∏ d, (t d : ℂ) ^ e d) 0 := by
    intro t ht
    have ht0 : ∀ d, |t d| < min (min r (1 / 100)) (Real.tanh ε) := fun d ↦ by
      rw [abs_of_pos (ht d).1]
      exact (ht d).2
    have ht1 : ∀ d, |t d| < r := fun d ↦
      (ht0 d).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have ht2 : ∀ d, |t d| < 1 / 100 := fun d ↦
      (ht0 d).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have ht3 : ∀ d, |t d| < Real.tanh ε := fun d ↦ (ht0 d).trans_le (min_le_right _ _)
    have hmem : ∀ d, t d ∈ Set.Ioo (-1 : ℝ) 1 := fun d ↦ by
      have := abs_lt.mp (ht2 d)
      constructor <;> linarith
    have hEq := hK (fun d ↦ Real.artanh (t d)) fun d ↦
      ⟨Real.artanh_pos ⟨(ht d).1, (hmem d).2⟩,
        (le_abs_self _).trans_lt (onsager_an_abs_artanh_lt (ht3 d))⟩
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
  have hcoeff := onsager_st_coeff_eq_zero_pos _ (lt_min (lt_min hr (by norm_num)) htε) key
  ext e
  have h := congrFun hcoeff e
  rw [map_sub, Pi.zero_apply, sub_eq_zero] at h
  exact h

end Ising3D
