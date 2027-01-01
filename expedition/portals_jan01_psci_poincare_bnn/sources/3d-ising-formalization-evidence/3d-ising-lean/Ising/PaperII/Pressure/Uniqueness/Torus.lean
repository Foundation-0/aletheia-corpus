import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Moments.Tori.Main
import Ising.PaperII.Pressure.Uniqueness.Coefficients

/-!
# Paper II, stage P2D: the torus functions `V⁻¹ log Q_V` converge to `f_y` on the disk

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), section 6.3
(`sections/06-magnetic-field.tex`), first paragraph of the proof of Theorem
`thm:pressure-uniqueness` (l.144-155).

For the periodic cube of side `L` (`V = L³`) and `y = e^{-4K}`, `K ≥ 0`, the polynomial
`Q_V(t, y)` is the library's `exAH_QR L K`, its zeros `r_j` (all of modulus one,
`ExAHMain.exAH_main_J32`) are `exAH_zeros L K`, and `f_y` is `hfScalar K`.

* `p2D_powerSum L K m = V⁻¹ Σ_j r_j^{-m}`; `p2D_powerSum_norm_le`: its modulus is at most one;
  `p2D_powerSum_eq`: it is `G_m(y)` for `L ≥ 2m` (the paper has `L > 2m`);
* `p2D_torusLog L K t = V⁻¹ Σ_j log(1 - t/r_j)`, "the logarithm vanishing at `t = 0`";
  `p2D_torusLog_spec`: it is holomorphic on the disk, vanishes at `0`, is a logarithm of
  `Q_V(t, y)^{1/V}`, and has the expansion `-Σ_{m ≥ 1} (t^m/m) V⁻¹ Σ_j r_j^{-m}`;
* `p2D_torusLog_sub_le`: `|V⁻¹ log Q_V(t, y) - f_y(t)| ≤ 2 r^{M+1}/((M+1)(1-r))` for `|t| ≤ r`
  and `L ≥ 2M` (the majorant `Σ r^m/m`);
* `p2D_torusLog_tendsto`: locally uniform convergence to `f_y` on the open unit disk.
-/

open Filter Topology Metric
open scoped Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The normalized inverse power sums of the zeros of `Q_V(·, y)`, `V = L³`, `y = e^{-4K}`:
`V⁻¹ Σ_{j=1}^{V} r_j^{-m}` (section 6.3, l.150). -/
def p2D_powerSum (L : ℕ) [NeZero L] (K : ℝ) (m : ℕ) : ℂ :=
  ((L : ℂ) ^ 3)⁻¹ * ((exAH_zeros L K).map fun r ↦ (r⁻¹) ^ m).sum

/-- The function `V⁻¹ log Q_V(t, y)` on the open unit disk, with "the logarithm vanishing at
`t = 0`" (section 6.3, l.146): `V⁻¹ Σ_j log(1 - t/r_j)` over the zeros `r_j` of `Q_V(·, y)`,
with the principal logarithm (each `1 - t/r_j` has positive real part for `|t| < 1`). -/
def p2D_torusLog (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) : ℂ :=
  ((L : ℂ) ^ 3)⁻¹ * ((exAH_zeros L K).map fun r ↦ Complex.log (1 - t / r)).sum

/-- **The inverse zeros.** For `K ≥ 0` there are `c_1, …, c_V` on the unit circle (the inverses
of the zeros `r_j`) with `Q_V(t, y) = Π_i (1 - c_i t)`,
`V⁻¹ Σ_j r_j^{-m} = V⁻¹ Σ_i c_i^m` and `V⁻¹ log Q_V(t, y) = V⁻¹ Σ_i log(1 - c_i t)`. -/
theorem p2D_torus_roots (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : Fin (L ^ 3) → ℂ, (∀ i, ‖c i‖ = 1) ∧
      (exAH_QR L K).map (algebraMap ℝ ℂ) =
        ∏ i, (1 - Polynomial.C (c i) * Polynomial.X) ∧
      (∀ m : ℕ, p2D_powerSum L K m = ((L : ℂ) ^ 3)⁻¹ * ∑ i, c i ^ m) ∧
      ∀ t : ℂ, p2D_torusLog L K t = ((L : ℂ) ^ 3)⁻¹ * ∑ i, Complex.log (1 - t * c i) := by
  obtain ⟨c, hc, hfac, hz⟩ := exAH_QR_exists_roots L K hK
  refine ⟨c, hc, hfac, fun m ↦ ?_, fun t ↦ ?_⟩
  · unfold p2D_powerSum
    rw [hz, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 2
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, inv_inv]
  · unfold p2D_torusLog
    rw [hz, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 2
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, div_inv_eq_mul]

/-- **"The expression in parentheses has modulus at most one"** (section 6.3, l.151): for
`K ≥ 0`, `|V⁻¹ Σ_j r_j^{-m}| ≤ 1` for every `m`. -/
theorem p2D_powerSum_norm_le (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    ‖p2D_powerSum L K m‖ ≤ 1 := by
  obtain ⟨c, hc, -, hp, -⟩ := p2D_torus_roots L hK
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  rw [hp m, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ i, c i ^ m‖ ≤ (L : ℝ) ^ 3 := by
    calc ‖∑ i, c i ^ m‖ ≤ ∑ i : Fin (L ^ 3), ‖c i ^ m‖ := norm_sum_le _ _
      _ = (L : ℝ) ^ 3 := by simp [norm_pow, hc]
  calc ((L : ℝ) ^ 3)⁻¹ * ‖∑ i, c i ^ m‖ ≤ ((L : ℝ) ^ 3)⁻¹ * (L : ℝ) ^ 3 := by gcongr
    _ = 1 := inv_mul_cancel₀ hL.ne'

/-- **"... and equals `G_m(y)` for `L > 2m`"** (section 6.3, l.151): for `K ≥ 0`, `m ≥ 1` and
`L ≥ 2m`, `V⁻¹ Σ_j r_j^{-m} = G_m(y)`, `y = e^{-4K}`. -/
theorem p2D_powerSum_eq (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) (m : ℕ) (hm : 1 ≤ m)
    (hL : 2 * m ≤ L) :
    p2D_powerSum L K m = ((Polynomial.aeval (exAE_y K) (exAE_q m) : ℝ) : ℂ) := by
  unfold p2D_powerSum
  rw [exAH_power_sums L K hK m hm, exAH_torus_stab m L hm hL]
  have hL1 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have he : Polynomial.aeval (exAE_y K) ((exAE_q m).map (Int.castRingHom ℚ)) =
      Polynomial.aeval (exAE_y K) (exAE_q m) := by
    rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  rw [he]
  push_cast
  field_simp

/-- **The logarithm of the torus polynomial** (section 6.3, l.146-150). For `K ≥ 0`: the
function `V⁻¹ log Q_V(·, y)` vanishes at `t = 0`, is holomorphic on the open unit disk,
satisfies `exp(V · V⁻¹ log Q_V(t, y)) = Q_V(t, y)` there, and
`V⁻¹ log Q_V(t, y) = -Σ_{m ≥ 1} (t^m/m) (V⁻¹ Σ_j r_j^{-m})` for `|t| < 1`. -/
theorem p2D_torusLog_spec (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) :
    p2D_torusLog L K 0 = 0 ∧ AnalyticOnNhd ℂ (p2D_torusLog L K) (ball 0 1) ∧
      (∀ t : ℂ, ‖t‖ < 1 → Complex.exp ((L : ℂ) ^ 3 * p2D_torusLog L K t) =
        ((exAH_QR L K).map (algebraMap ℝ ℂ)).eval t) ∧
      ∀ t : ℂ, ‖t‖ < 1 →
        HasSum (fun m : ℕ ↦ -(t ^ (m + 1) / ((m : ℂ) + 1) * p2D_powerSum L K (m + 1)))
          (p2D_torusLog L K t) := by
  obtain ⟨c, hc, hfac, hp, hl⟩ := p2D_torus_roots L hK
  have hL0 : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hnorm : ∀ (t : ℂ) (i : Fin (L ^ 3)), ‖t * c i‖ = ‖t‖ := fun t i ↦ by
    rw [norm_mul, hc i, mul_one]
  have hslit : ∀ t : ℂ, ‖t‖ < 1 → ∀ i, 1 - t * c i ∈ Complex.slitPlane := by
    intro t ht i
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 : |(t * c i).re| < 1 := (Complex.abs_re_le_norm (t * c i)).trans_lt (by
      rw [hnorm]
      exact ht)
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_lt.mp h1).2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl]
    simp
  · intro t ht
    have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.1 ht
    have hfun : p2D_torusLog L K =
        fun t ↦ ((L : ℂ) ^ 3)⁻¹ * ∑ i, Complex.log (1 - t * c i) := funext hl
    rw [hfun]
    have hsum : AnalyticAt ℂ (fun t : ℂ ↦ ∑ i, Complex.log (1 - t * c i)) t := by
      refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
      have h1 : AnalyticAt ℂ (fun t : ℂ ↦ 1 - t * c i) t :=
        analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
      exact h1.clog (hslit t ht1 i)
    exact analyticAt_const.mul hsum
  · intro t ht
    rw [hl t, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul, Complex.exp_sum, hfac,
      Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht i)), Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  · intro t ht
    have hi : ∀ i : Fin (L ^ 3), HasSum (fun m : ℕ ↦ -((t * c i) ^ (m + 1) / ((m : ℂ) + 1)))
        (Complex.log (1 - t * c i)) := by
      intro i
      have h := Complex.hasSum_taylorSeries_neg_log (z := t * c i) (by
        rw [hnorm]
        exact ht)
      have h1 := ((hasSum_nat_add_iff' 1).2 h).neg
      simpa using h1
    have hs := (hasSum_sum (s := Finset.univ) fun i _ ↦ hi i).mul_left (((L : ℂ) ^ 3)⁻¹)
    rw [hl t]
    have hfun : (fun m : ℕ ↦ -(t ^ (m + 1) / ((m : ℂ) + 1) * p2D_powerSum L K (m + 1))) =
        fun m : ℕ ↦ ((L : ℂ) ^ 3)⁻¹ * ∑ i, -((t * c i) ^ (m + 1) / ((m : ℂ) + 1)) := by
      funext m
      rw [hp (m + 1), Finset.sum_neg_distrib, ← Finset.sum_div]
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    rw [hfun]
    exact hs

/-- **The majorant** (section 6.3, l.152-153): for `K ≥ 0`, `L ≥ 2M`, `0 ≤ r < 1` and
`|t| ≤ r`, `|V⁻¹ log Q_V(t, y) - f_y(t)| ≤ 2 r^{M+1}/((M+1)(1-r))`. -/
theorem p2D_torusLog_sub_le (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) (M : ℕ)
    (hL : 2 * M ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {t : ℂ} (ht : ‖t‖ ≤ r) :
    ‖p2D_torusLog L K t - hfScalar K t‖ ≤ 2 * r ^ (M + 1) / ((M + 1) * (1 - r)) := by
  have ht1 : ‖t‖ < 1 := ht.trans_lt hr1
  have hA := (p2D_torusLog_spec L hK).2.2.2 t ht1
  have hA2 : HasSum (fun m : ℕ ↦ -(p2D_powerSum L K m / (m : ℂ)) * t ^ m)
      (p2D_torusLog L K t) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, neg_zero,
      zero_mul, sub_zero]
    have hfun : (fun m : ℕ ↦ -(p2D_powerSum L K (m + 1) / ((m + 1 : ℕ) : ℂ)) * t ^ (m + 1)) =
        fun m : ℕ ↦ -(t ^ (m + 1) / ((m : ℂ) + 1) * p2D_powerSum L K (m + 1)) := by
      funext m
      push_cast
      ring
    rw [hfun]
    exact hA
  have hB : HasSum (fun m : ℕ ↦ (mayerCoeff m K : ℂ) * t ^ m) (hfScalar K t) :=
    (hfScalar_summable hK ht1).hasSum
  refine p2D_tail_bound (fun m ↦ -(p2D_powerSum L K m / (m : ℂ)))
    (fun m ↦ (mayerCoeff m K : ℂ)) M (fun m hm ↦ ?_) (fun m hm ↦ ?_) (fun m hmM ↦ ?_) hr0 hr1
    ht hA2 hB
  · have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [norm_neg, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (p2D_powerSum_norm_le L hK m) hm0.le
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (mayerCoeff_spec K hK).2.2.1 m hm
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [(mayerCoeff_spec K hK).2.1]
    · have hm1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      show -(p2D_powerSum L K m / (m : ℂ)) = (mayerCoeff m K : ℂ)
      rw [p2D_powerSum_eq L hK m hm0 (by omega), exAE_q_eval_y m K]
      push_cast
      field_simp

/-- **`V⁻¹ log Q_V(·, y) → f_y` locally uniformly on the disk** (section 6.3, l.152-153): for
`K ≥ 0` the torus functions converge to `f_y = hfScalar K`, locally uniformly on the open unit
disk, as the side of the cube tends to infinity. -/
theorem p2D_torusLog_tendsto {K : ℝ} (hK : 0 ≤ K) :
    TendstoLocallyUniformlyOn (fun (L : ℕ) (t : ℂ) ↦ p2D_torusLog (L + 1) K t) (hfScalar K)
      atTop (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε t₀ ht₀
  have ht₀1 : ‖t₀‖ < 1 := mem_ball_zero_iff.1 ht₀
  obtain ⟨r, hr0, hr1⟩ : ∃ r, ‖t₀‖ < r ∧ r < 1 := exists_between ht₀1
  have hrpos : 0 ≤ r := (norm_nonneg _).trans hr0.le
  have h1r : 0 < 1 - r := by linarith
  have hlim : Tendsto (fun M : ℕ ↦ 2 * r ^ (M + 1) / (((M : ℝ) + 1) * (1 - r))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ 2 / (1 - r) * r ^ (M + 1)) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hrpos hr1).comp
        (tendsto_add_atTop_nat 1)).const_mul (2 / (1 - r))
      rw [mul_zero] at h
      exact h
    refine squeeze_zero (fun M ↦ ?_) (fun M ↦ ?_) h1
    · have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hrpos _)) (mul_pos hM1 h1r).le
    · have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hp : 0 ≤ r ^ (M + 1) := pow_nonneg hrpos _
      rw [div_le_iff₀ (mul_pos hM1 h1r)]
      have he : 2 / (1 - r) * r ^ (M + 1) * (((M : ℝ) + 1) * (1 - r)) =
          2 * r ^ (M + 1) * ((M : ℝ) + 1) := by
        field_simp
      rw [he]
      nlinarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) M)]
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨ball 0 r, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hr0)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M)] with L hL t ht
  rw [dist_comm, dist_eq_norm]
  exact (p2D_torusLog_sub_le (L + 1) hK M (by omega) hrpos hr1
    (mem_ball_zero_iff.1 ht).le).trans_lt hM

end

end Ising3D
