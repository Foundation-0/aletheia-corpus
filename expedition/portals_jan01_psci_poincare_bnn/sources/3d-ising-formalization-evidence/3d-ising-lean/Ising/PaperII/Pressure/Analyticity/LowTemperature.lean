import Ising.PaperII.Pressure.Analyticity.Layers
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.ClosedForms.Criteria.LowTemperatureBoundary

/-!
# Paper II, stage P2M: the low-temperature expansion of the zero-field pressure

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C
(`appendices/C-series-expansions.tex`) l.75-102, audit entries C.22 and C.23 (eq:lt-pressure).

* `p2M_plus_le_free`, `p2M_plus_pressure_tendsto`: for `K ≥ 0` the zero-field pressure with plus
  boundary conditions on the cubes, `L^{-3} log Z_L^+(K, 0)`, has the same limit `ψ_{3D}(y, 0)` as
  with free or periodic boundary conditions (a boundary term `6 K L²`);
* `p2M_plus_normalization`: the pressure on a cube with plus boundary conditions is
  `K (3 + 3/L) + L^{-3} log Q_{LLL}(1, y)`;
* `p2M_second_term_tendsto`: the second term tends to
  `ψ_{3D}(y, 0) + (3/4) log y = ψ_{3D}(y, 0) - 3K`, for every `0 < y ≤ 1`;
* `p2M_gL L w`: the function `L^{-3} log Q_{LLL}(1, w)` for complex `|w| < ρ = e^{-24}`, the branch
  which vanishes at `w = 0`; `p2M_gLim w = Σ_s C_s^*(1) w^s`, `C_s^*(t) = [y^s] f(t, y)`
  (`p2Q_magLayer s`);
* `p2M_low_temperature` (C.22): locally uniform convergence `p2M_gL L → p2M_gLim`, the value of the
  limit at real `0 < y < ρ`, convergence of the Taylor coefficients;
* `p2M_lt_pressure` (C.23, eq:lt-pressure): the Taylor coefficients at `y = 0` of the subtracted
  pressure.
-/

open Filter Topology Metric
open scoped Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### Plus boundary conditions at zero field -/

/-- **Free versus plus boundary, the second inequality**: for `K ≥ 0` and `L ≥ 1`,
`Z_L^+(K) ≤ e^{6 K L²} Z_L^{free}(K)`. (The first one is `noGoJ_lowT_partitionFn_cube_le`.) -/
theorem p2M_plus_le_free (L : ℕ) (hL : 1 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    lowT_Z L K K ≤ Real.exp (K * (6 * (L : ℝ) ^ 2)) *
      partitionFn (lowT_cube L) (fun _ ↦ K) 0 := by
  rw [lowT_Z, noGoJ_lowT_vec_const K, quickEvalHt_sum, partitionFn, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [boltzmann, one_mul, ← Real.exp_add, zero_mul, add_zero]
  refine Real.exp_le_exp.2 ?_
  rw [quickEvalHt_energy, ← Finset.sum_sdiff (noGoJ_lowT_bonds_subset (lowT_cube L)),
    ← noGoJ_lowT_card_extra L hL]
  have hspin : ∀ x : Site, |spin S x| = 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [spin, hx]
  have h1 : ∑ b ∈ quickEvalHt_plusBonds (lowT_cube L) \ bonds (lowT_cube L),
      K * (spin S b.1 * spin S (b.1 + unitVec b.2)) ≤
        K * ((quickEvalHt_plusBonds (lowT_cube L) \ bonds (lowT_cube L)).card : ℝ) := by
    calc ∑ b ∈ quickEvalHt_plusBonds (lowT_cube L) \ bonds (lowT_cube L),
          K * (spin S b.1 * spin S (b.1 + unitVec b.2))
        ≤ ∑ _b ∈ quickEvalHt_plusBonds (lowT_cube L) \ bonds (lowT_cube L), K := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          have h2 : spin S b.1 * spin S (b.1 + unitVec b.2) ≤ 1 := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, hspin, hspin, one_mul]
          nlinarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ b ∈ bonds (lowT_cube L), K * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ∑ b ∈ bonds (lowT_cube L), K * spin S b.1 * spin S (b.1 + unitVec b.2) :=
    Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
  linarith

/-- **The zero-field pressure with plus boundary conditions has the limit `ψ_{3D}(y, 0)`**, for
every `K ≥ 0`: `L^{-3} log Z_L^+(K) → ψ_{3D}(e^{-4K}, 0)`. -/
theorem p2M_plus_pressure_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L K K) / (L : ℝ) ^ 3) atTop (𝓝 (isoPressure K)) := by
  have hfree := noGoJ_lowT_tendsto_cube K
  have hcorr : Tendsto (fun L : ℕ ↦ 6 * K * (1 / (L : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 * K)
    rwa [mul_zero] at h
  have hlow := hfree.sub hcorr
  have hup := hfree.add hcorr
  rw [sub_zero] at hlow
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have hZ := partitionFn_pos (lowT_cube L) (fun _ ↦ K) 0
    have hle := Real.log_le_log hZ (noGoJ_lowT_partitionFn_cube_le L hL hK)
    rw [Real.log_mul (Real.exp_pos _).ne' (noGoJ_lowT_Z_pos L K).ne', Real.log_exp] at hle
    have h1 : 6 * K * (1 / (L : ℝ)) = K * (6 * (L : ℝ) ^ 2) / (L : ℝ) ^ 3 := by field_simp
    rw [h1, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
    have hZ := partitionFn_pos (lowT_cube L) (fun _ ↦ K) 0
    have hle := Real.log_le_log (noGoJ_lowT_Z_pos L K) (p2M_plus_le_free L hL hK)
    rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hle
    have h1 : 6 * K * (1 / (L : ℝ)) = K * (6 * (L : ℝ) ^ 2) / (L : ℝ) ^ 3 := by field_simp
    rw [h1, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `Q_{LLL}(1, y) ≥ 1` for real `y ≥ 0`. -/
theorem p2M_one_le_Q1 (L : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    1 ≤ Polynomial.aeval y (p2M_Q1 L) := by
  rw [p2M_Q1_aeval]
  have h := Finset.single_le_sum (f := fun S : Finset Site ↦ y ^ isoFld_half S)
    (fun S _ ↦ pow_nonneg hy _) (Finset.empty_mem_powerset (lowT_cube L))
  have h0 : isoFld_half ∅ = 0 := by simp [isoFld_half, lowT_bdry]
  simpa [h0] using h

/-- The plus-boundary partition function `isoFld_Z L K 0` at zero field is `lowT_Z L K K`. -/
theorem p2M_isoFld_Z_zero (L : ℕ) (K : ℝ) : isoFld_Z L K 0 = lowT_Z L K K := by
  rw [isoFld_Z, lowT_Z, noGoJ_lowT_vec_const K]
  simp only [zero_mul, Real.exp_zero]

/-- **The zero-field partition function and pressure on a cube with plus boundary conditions**
(appendix C, l.84-85): `Z_L^+(K, 0) = e^{3K(L³ + L²)} Q_{LLL}(1, y)` and
`L^{-3} log Z_L^+(K, 0) = K (3 + 3/L) + L^{-3} log Q_{LLL}(1, y)`, `y = e^{-4K}`, for `L ≥ 1` and
every real `K`. -/
theorem p2M_plus_normalization (L : ℕ) (hL : 1 ≤ L) (K : ℝ) :
    isoFld_Z L K 0 = Real.exp (3 * K * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2)) *
        Polynomial.aeval (exAE_y K) (p2M_Q1 L) ∧
      Real.log (isoFld_Z L K 0) / (L : ℝ) ^ 3 =
        K * (3 + 3 / (L : ℝ)) +
          Real.log (Polynomial.aeval (exAE_y K) (p2M_Q1 L)) / (L : ℝ) ^ 3 := by
  have h1 : isoFld_Z L K 0 = Real.exp (3 * K * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2)) *
      Polynomial.aeval (exAE_y K) (p2M_Q1 L) := by
    rw [isoFld_normalization L hL K 0, p2M_Q1_aeval, isoFld_Xi, map_sum, map_sum]
    congr 1
    · rw [zero_mul, add_zero]
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp [exAE_y]
  refine ⟨h1, ?_⟩
  have hQ : 0 < Polynomial.aeval (exAE_y K) (p2M_Q1 L) :=
    zero_lt_one.trans_le (p2M_one_le_Q1 L _ (Real.exp_pos _).le)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [h1, Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp]
  field_simp

/-- **"For real `y > 0` the second term tends to `ψ_{3D}(y, 0) - 3K`"** (appendix C, l.91-93). It
holds for every `0 < y ≤ 1`, `K = -(1/4) log y`:
`L^{-3} log Q_{LLL}(1, y) → ψ_{3D}(y, 0) + (3/4) log y`. -/
theorem p2M_second_term_tendsto (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun L : ℕ ↦ Real.log (Polynomial.aeval y (p2M_Q1 L)) / (L : ℝ) ^ 3) atTop
      (𝓝 (p2F_psi3D y 0 + 3 / 4 * Real.log y)) := by
  set K := p2F_K y with hKdef
  have hK : 0 ≤ K := p2F_K_nonneg y hy
  have hyK : exAE_y K = y := p2F_y_K y hy.1
  have h1 := p2M_plus_pressure_tendsto K hK
  have h2 : Tendsto (fun L : ℕ ↦ K * (3 + 3 * (1 / (L : ℝ)))) atTop (𝓝 (K * (3 + 3 * 0))) :=
    ((tendsto_one_div_atTop_nhds_zero_nat.const_mul 3).const_add 3).const_mul K
  have h3 := h1.sub h2
  have h4 : isoPressure K - K * (3 + 3 * 0) = p2F_psi3D y 0 + 3 / 4 * Real.log y := by
    have h5 : p2F_psi3D y 0 = isoPressure K := rfl
    have h6 : K = -(1 / 4) * Real.log y := rfl
    rw [h5, h6]
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h5 := (p2M_plus_normalization L hL K).2
  rw [p2M_isoFld_Z_zero, hyK] at h5
  rw [h5]
  ring

/-! ### The complex neighbourhood of `y = 0` -/

noncomputable section

/-- `L^{-3} log Q_{LLL}(1, w)` for complex `w`, `|w| < ρ = e^{-24}`: the sum of the formal
logarithm, which is the branch vanishing at `w = 0` (`p2M_gL_spec`). -/
def p2M_gL (L : ℕ) : ℂ → ℂ :=
  p2M_ser fun s ↦ ((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3

/-- The limit function `Σ_s C_s^*(1) w^s`, `C_s^*(t) = [y^s] f(t, y)`. -/
def p2M_gLim : ℂ → ℂ := p2M_ser fun s ↦ (((p2Q_magLayer s).eval 1 : ℚ) : ℂ)

end

/-- `Q_{LLL}(1, w)` as a complex polynomial. -/
theorem p2M_Q1C (L : ℕ) : ((p2M_Q1 L).map (Int.castRingHom ℂ)).coeff 0 = 1 ∧
    (∀ w : ℂ, ((p2M_Q1 L).map (Int.castRingHom ℂ)).eval w = Polynomial.aeval w (p2M_Q1 L)) ∧
    ((p2M_Q1 L).map (Int.castRingHom ℂ)).natDegree ≤ 3 * L ^ 3 ∧
    ∀ s : ℕ, p2M_logC ((p2M_Q1 L).map (Int.castRingHom ℂ)) s = ((p2M_layer L s : ℚ) : ℂ) := by
  refine ⟨by rw [Polynomial.coeff_map, p2M_Q1_coeff_zero, map_one], fun w ↦ ?_,
    (Polynomial.natDegree_map_le).trans (p2M_Q1_natDegree_le L), fun s ↦ ?_⟩
  · rw [Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  · have hg0 : PowerSeries.constantCoeff
        ((((p2M_Q1 L).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) - 1) = 0 := by
      rw [map_sub, map_one, Polynomial.constantCoeff_coe, Polynomial.coeff_map, p2M_Q1_coeff_zero,
        map_one, sub_self]
    have h1 := congrArg (PowerSeries.coeff s) (PowerSeries.map_subst (h := algebraMap ℚ ℂ)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hg0) (PowerSeries.log ℚ))
    have h2 : PowerSeries.map (algebraMap ℚ ℂ)
        ((((p2M_Q1 L).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) - 1) =
        (((p2M_Q1 L).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) - 1 := by
      rw [map_sub, map_one]
      congr 1
      ext k
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map,
        Polynomial.coeff_map]
      simp
    rw [p2M_logC, p2M_layer]
    have h3 : PowerSeries.coeff s (PowerSeries.map (algebraMap ℚ ℂ)
        ((PowerSeries.log ℚ).subst
          ((((p2M_Q1 L).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) - 1) : PowerSeries ℚ)) =
        PowerSeries.coeff s ((PowerSeries.log ℂ).subst
          ((((p2M_Q1 L).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) - 1) : PowerSeries ℂ) := by
      rw [← h2, ← PowerSeries.map_log (algebraMap ℚ ℂ)]
      exact h1
    rw [← h3, PowerSeries.coeff_map, eq_ratCast]

/-- `Q_{LLL}(1, w)` has no zero for `|w| ≤ ρ = e^{-24}`, for every `L`. -/
theorem p2M_Q1_ne_zero (L : ℕ) (w : ℂ) (hw : ‖w‖ ≤ lowTA_rho) :
    Polynomial.aeval w (p2M_Q1 L) ≠ 0 := by
  have h := lowTA_Xi_ne_zero L (w, w) hw hw
  rw [lowTA_aeval_Xi] at h
  rw [p2M_Q1_aeval]
  refine fun h0 ↦ h (Eq.trans (Finset.sum_congr rfl fun S _ ↦ ?_) h0)
  rw [isoFld_half_eq, pow_add]

/-- **Coefficient bound uniform in the volume**: `|L^{-3} [y^s] log Q_{LLL}(1, y)| ρ^s ≤ 3`. -/
theorem p2M_layer_bound (L s : ℕ) :
    ‖((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3‖ * lowTA_rho ^ s ≤ 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := p2M_Q1C L
  have h4 := p2M_logC_bound _ h0 lowTA_rho lowTA_rho_pos
    (fun z hz ↦ by rw [h1]; exact p2M_Q1_ne_zero L z hz.le) s
  rw [h3] at h4
  have h5 : ‖((p2M_layer L s : ℚ) : ℂ)‖ * lowTA_rho ^ s ≤ 3 * (L : ℝ) ^ 3 :=
    h4.trans (by exact_mod_cast h2)
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp
  · have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    rw [norm_div, norm_pow, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ hL3]
    exact h5

/-- **The second term for complex `y`**: for every `L ≥ 1`, `p2M_gL L` is analytic on
`|w| < ρ = e^{-24}`, vanishes at `0`, satisfies `exp(L³ p2M_gL L w) = Q_{LLL}(1, w)`, and at real
`0 ≤ y < ρ` it is the real number `L^{-3} log Q_{LLL}(1, y)`. Its Taylor coefficients are
`L^{-3} [y^s] log Q_{LLL}(1, y)`. -/
theorem p2M_gL_spec (L : ℕ) (hL : 1 ≤ L) :
    AnalyticOnNhd ℂ (p2M_gL L) (ball 0 lowTA_rho) ∧ p2M_gL L 0 = 0 ∧
    (∀ w ∈ ball (0 : ℂ) lowTA_rho,
      Complex.exp ((L : ℂ) ^ 3 * p2M_gL L w) = Polynomial.aeval w (p2M_Q1 L)) ∧
    (∀ y : ℝ, 0 ≤ y → y < lowTA_rho →
      p2M_gL L (y : ℂ) = ((Real.log (Polynomial.aeval y (p2M_Q1 L)) / (L : ℝ) ^ 3 : ℝ) : ℂ)) ∧
    ∀ s : ℕ, iteratedDeriv s (p2M_gL L) 0 / s.factorial =
      ((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3 := by
  have hρ := lowTA_rho_pos
  have hb := p2M_layer_bound L
  obtain ⟨h0, h1, h2, h3⟩ := p2M_Q1C L
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hzero : p2M_layer L 0 = 0 := by
    have h4 := p2M_logC_zero _ h0
    rw [h3] at h4
    exact_mod_cast h4
  have hmul : ∀ w : ℂ, (L : ℂ) ^ 3 * p2M_gL L w =
      p2M_ser (p2M_logC ((p2M_Q1 L).map (Int.castRingHom ℂ))) w := by
    intro w
    rw [p2M_gL, p2M_ser, p2M_ser, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    rw [h3]
    field_simp
  have hexp : ∀ w ∈ ball (0 : ℂ) lowTA_rho,
      Complex.exp ((L : ℂ) ^ 3 * p2M_gL L w) = Polynomial.aeval w (p2M_Q1 L) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [hmul, p2M_exp_log _ h0 lowTA_rho hρ
      (fun z hz ↦ by rw [h1]; exact p2M_Q1_ne_zero L z hz.le) w hw, h1]
  refine ⟨p2M_ser_analytic _ _ 3 hρ hb, ?_, hexp, fun y hy0 hy ↦ ?_,
    p2M_ser_taylor _ _ 3 hρ hb⟩
  · rw [p2M_gL, p2M_ser, tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero], hzero]
    simp
  · have hreal : (L : ℂ) ^ 3 * p2M_gL L (y : ℂ) =
        ((∑' s : ℕ, ((p2M_layer L s : ℚ) : ℝ) * y ^ s : ℝ) : ℂ) := by
      rw [hmul, p2M_ser, Complex.ofReal_tsum]
      refine tsum_congr fun s ↦ ?_
      rw [h3]
      push_cast
      rfl
    have hmem : (y : ℂ) ∈ ball (0 : ℂ) lowTA_rho := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy0]
      exact hy
    have h4 := hexp _ hmem
    have h5 : Polynomial.aeval (y : ℂ) (p2M_Q1 L) =
        ((Polynomial.aeval y (p2M_Q1 L) : ℝ) : ℂ) :=
      Polynomial.aeval_algebraMap_apply ℂ y (p2M_Q1 L)
    rw [hreal, h5, ← Complex.ofReal_exp, Complex.ofReal_inj] at h4
    rw [← h4, Real.log_exp, Complex.ofReal_div, ← hreal]
    push_cast
    field_simp

/-- **Audit C.22** (appendix C, l.88-96). With `ρ = e^{-24}` and
`g_L(w) = L^{-3} log Q_{LLL}(1, w)` on `|w| < ρ` (`p2M_gL`, specified by `p2M_gL_spec`):
(1) for real `0 < y ≤ 1`, in particular in the neighbourhood, the second term tends to
`ψ_{3D}(y, 0) - 3K = ψ_{3D}(y, 0) + (3/4) log y`;
(2) (Vitali) the functions `g_L` converge locally uniformly on the complex disk `|w| < ρ`; the
limit `g = p2M_gLim` is analytic there;
(3) at real `0 < y < ρ` the limit is the subtracted pressure `ψ_{3D}(y, 0) + (3/4) log y`;
(4) (Cauchy) the Taylor coefficients of `g_L` at `0` converge to those of `g`. -/
theorem p2M_low_temperature :
    (∀ y ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun L : ℕ ↦ Real.log (Polynomial.aeval y (p2M_Q1 L)) / (L : ℝ) ^ 3) atTop
        (𝓝 (p2F_psi3D y 0 + 3 / 4 * Real.log y))) ∧
    (TendstoLocallyUniformlyOn (fun L : ℕ ↦ p2M_gL L) p2M_gLim atTop (ball 0 lowTA_rho) ∧
      AnalyticOnNhd ℂ p2M_gLim (ball 0 lowTA_rho)) ∧
    (∀ y : ℝ, 0 < y → y < lowTA_rho →
      p2M_gLim (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ)) ∧
    ∀ s : ℕ, Tendsto (fun L : ℕ ↦ iteratedDeriv s (p2M_gL L) 0 / s.factorial) atTop
        (𝓝 (iteratedDeriv s p2M_gLim 0 / s.factorial)) ∧
      iteratedDeriv s p2M_gLim 0 / s.factorial = (((p2Q_magLayer s).eval 1 : ℚ) : ℂ) := by
  have hρ := lowTA_rho_pos
  have hρ1 : lowTA_rho ≤ 1 := by
    rw [lowTA_rho, Real.exp_le_one_iff]
    norm_num
  have hlim : ∀ s : ℕ, Tendsto (fun L : ℕ ↦ ((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3) atTop
      (𝓝 (((p2Q_magLayer s).eval 1 : ℚ) : ℂ)) := by
    intro s
    have h := (Complex.continuous_ofReal.tendsto _).comp (p2M_layer_tendsto s)
    simp only [Complex.ofReal_ratCast] at h
    refine h.congr fun L ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    rfl
  obtain ⟨hb, hunif⟩ := p2M_ser_tendsto
    (fun L s ↦ ((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3)
    (fun s ↦ (((p2Q_magLayer s).eval 1 : ℚ) : ℂ)) lowTA_rho 3 hρ
    (Eventually.of_forall fun L ↦ p2M_layer_bound L) hlim
  have htay : ∀ s : ℕ, iteratedDeriv s p2M_gLim 0 / s.factorial =
      (((p2Q_magLayer s).eval 1 : ℚ) : ℂ) := p2M_ser_taylor _ _ 3 hρ hb
  refine ⟨p2M_second_term_tendsto, ⟨hunif, p2M_ser_analytic _ _ 3 hρ hb⟩, fun y hy0 hy ↦ ?_,
    fun s ↦ ⟨?_, htay s⟩⟩
  · have hmem : (y : ℂ) ∈ ball (0 : ℂ) lowTA_rho := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      exact hy
    have h1 : Tendsto (fun L : ℕ ↦ p2M_gL L (y : ℂ)) atTop (𝓝 (p2M_gLim (y : ℂ))) :=
      hunif.tendsto_at hmem
    have h2 := (Complex.continuous_ofReal.tendsto _).comp
      (p2M_second_term_tendsto y ⟨hy0, hy.le.trans hρ1⟩)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact ((p2M_gL_spec L hL).2.2.2.1 y hy0.le hy).symm
  · rw [htay s]
    refine (hlim s).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact ((p2M_gL_spec L hL).2.2.2.2 s).symm

/-- **Audit C.23, (eq:lt-pressure)** (appendix C, l.97-102):
`[y^s](ψ_{3D}(y, 0) + (3/4) log y) = C_s^*(1) = -Σ_{m=1}^{⌊(s/3)^{3/2}⌋} [y^s] G_m(y)/m`, `s ≥ 1`.

(1) The function `ψ_{3D}(y, 0) + (3/4) log y` of real `y > 0` has an analytic continuation to a
complex neighbourhood of `y = 0`, and for every such continuation `g` the Taylor coefficient
`[y^s] g = g^{(s)}(0)/s!` is `C_s^*(1)`, `C_s^*(t) = [y^s] f(t, y)`, and has the stated value,
`s ≥ 1`; the constant term is `0`.
(2) For real `0 < y < e^{-24}` the expansion converges to the subtracted pressure:
`ψ_{3D}(y, 0) + (3/4) log y = Σ_{s ≥ 1} C_s^*(1) y^s`, absolutely. -/
theorem p2M_lt_pressure :
    ((∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
        ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), g (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ)) ∧
      ∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 →
        (∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), g (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ)) →
        g 0 = 0 ∧ ∀ s : ℕ, 1 ≤ s →
          iteratedDeriv s g 0 / s.factorial = (((p2Q_magLayer s).eval 1 : ℚ) : ℂ) ∧
          (p2Q_magLayer s).eval 1 =
            -∑ m ∈ Finset.Icc 1 ⌊((s : ℝ) / 3) ^ (3 / 2 : ℝ)⌋₊, ((exAE_q m).coeff s : ℚ) / m) ∧
    ∀ y : ℝ, 0 < y → y < Real.exp (-24) →
      (Summable fun s : ℕ ↦ |(((p2Q_magLayer (s + 1)).eval 1 : ℚ) : ℝ) * y ^ (s + 1)|) ∧
      HasSum (fun s : ℕ ↦ (((p2Q_magLayer (s + 1)).eval 1 : ℚ) : ℝ) * y ^ (s + 1))
        (p2F_psi3D y 0 + 3 / 4 * Real.log y) := by
  have hρ := lowTA_rho_pos
  obtain ⟨-, ⟨-, han⟩, hreal, htay⟩ := p2M_low_temperature
  have hC0 : (p2Q_magLayer 0).eval 1 = 0 := by
    rw [p2M_Cstar_eq]
    simp [Real.zero_rpow]
  have hev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      p2M_gLim (y : ℂ) = ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with y hy
    exact hreal y hy.1 hy.2
  have hb : ∀ s : ℕ, ‖(((p2Q_magLayer s).eval 1 : ℚ) : ℂ)‖ * lowTA_rho ^ s ≤ 3 := by
    intro s
    have h1 : Tendsto (fun L : ℕ ↦ ((p2M_layer L s : ℚ) : ℂ) / (L : ℂ) ^ 3) atTop
        (𝓝 (((p2Q_magLayer s).eval 1 : ℚ) : ℂ)) := by
      have h2 := (htay s).1
      rw [(htay s).2] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      exact (p2M_gL_spec L hL).2.2.2.2 s
    exact le_of_tendsto' (h1.norm.mul_const _) fun L ↦ p2M_layer_bound L s
  refine ⟨⟨⟨p2M_gLim, han 0 (mem_ball_self hρ), hev⟩, fun g hg hgev ↦ ?_⟩, fun y hy0 hy ↦ ?_⟩
  · have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = p2M_gLim z := by
      have h1 : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          exact Complex.ofReal_ne_zero.2 hy.ne'
      refine h1.frequently (Eventually.frequently ?_)
      filter_upwards [hgev, hev] with y h2 h3
      rw [h2, h3]
    have heq : g =ᶠ[𝓝 0] p2M_gLim :=
      (hg.frequently_eq_iff_eventually_eq (han 0 (mem_ball_self hρ))).1 hfreq
    refine ⟨?_, fun s _ ↦ ⟨?_, p2M_Cstar_eq s⟩⟩
    · rw [heq.self_of_nhds]
      have h1 := (htay 0).2
      rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hC0, Rat.cast_zero] at h1
      exact h1
    · have h1 : iteratedDeriv s g 0 = iteratedDeriv s p2M_gLim 0 := heq.iteratedDeriv_eq s
      rw [h1]
      exact (htay s).2
  · have hy' : ‖(y : ℂ)‖ < lowTA_rho := by
      rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]
      exact hy
    have h1 := p2M_ser_summable _ lowTA_rho 3 hb (y : ℂ) hy'
    have h2 : Summable fun s : ℕ ↦ |(((p2Q_magLayer s).eval 1 : ℚ) : ℝ) * y ^ s| := by
      refine h1.congr fun s ↦ ?_
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    have h3 : HasSum (fun s : ℕ ↦ (((p2Q_magLayer s).eval 1 : ℚ) : ℝ) * y ^ s)
        (p2F_psi3D y 0 + 3 / 4 * Real.log y) := by
      have h4 := h2.of_abs.hasSum
      have h5 : ((∑' s : ℕ, (((p2Q_magLayer s).eval 1 : ℚ) : ℝ) * y ^ s : ℝ) : ℂ) =
          ((p2F_psi3D y 0 + 3 / 4 * Real.log y : ℝ) : ℂ) := by
        rw [← hreal y hy0 hy, p2M_gLim, p2M_ser, Complex.ofReal_tsum]
        push_cast
        rfl
      rwa [Complex.ofReal_inj.1 h5] at h4
    refine ⟨(summable_nat_add_iff 1).2 h2, ?_⟩
    have h4 := (hasSum_nat_add_iff' 1).2 h3
    rw [Finset.sum_range_one, hC0, Rat.cast_zero, zero_mul, sub_zero] at h4
    exact h4

end Ising3D
