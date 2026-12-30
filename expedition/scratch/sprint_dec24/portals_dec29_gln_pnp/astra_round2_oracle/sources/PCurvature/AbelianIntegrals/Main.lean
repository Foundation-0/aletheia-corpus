import PCurvature.AbelianIntegrals.ChudnovskyCriterion
import PCurvature.AbelianIntegrals.GeneralDivisorWeights
import PCurvature.Basic.ZeroCurvature
import PCurvature.EquivalentForms.Eisenstein

namespace PCurvatureTheory
open MvPowerSeries NumberField NNReal
open scoped LaurentSeries PowerSeries Polynomial
variable {K : Type} [Field K] [NumberField K]

namespace Abel

theorem mem_conv_of_weights {g : ℕ} {r ρ : ℝ≥0} (h1 : ρ ≤ 1) {b f : MvPowerSeries (Fin g) K} (hb : b ∈ conv r) {v : ℕ → K} {A : ℝ}
    (hv : ∀ n, house (v n) * (ρ : ℝ) ^ n ≤ A) (h : ∀ α, coeff α f = v (wt α) * coeff α b) : f ∈ conv (ρ ^ g * r) := by
  refine Summable.of_nonneg_of_le (fun α => mul_nonneg (house_nonneg _) (by positivity)) (fun α => ?_) (Summable.mul_left A hb)
  have := house_nonneg (v (wt α))
  have := house_nonneg (coeff α b)
  calc _ ≤ house (v (wt α)) * house (coeff α b) * ((ρ : ℝ) ^ wt α * (r : ℝ) ^ α.degree) := by
        rw [h, NNReal.coe_mul, mul_pow, NNReal.coe_pow, ← pow_mul]
        gcongr ?_ * (?_ * _)
        exacts [house_mul_le _ _, pow_le_pow_of_le_one ρ.2 h1 (wt_le α)]
    _ ≤ _ := by rw [mul_mul_mul_comm]; gcongr; exact hv _

theorem exists_house_coe_le {ρ : ℝ≥0} (h0 : 0 < ρ) {y : K⟦X⟧} (h : y ∈ conv ρ) (k : ℤ) :
    ∃ A, ∀ n : ℕ, house ((y : K⸨X⸩).coeff (k + n)) * (ρ : ℝ) ^ n ≤ A := by
  obtain ⟨A, hA⟩ := exists_house_le h
  refine ⟨max 0 (A / (ρ : ℝ) ^ k), fun n => ?_⟩
  obtain hk | hk := lt_or_ge (k + n) 0
  · simp [PowerSeries.coeff_coe, hk, house]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).2 ?_)
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by positivity), add_comm (n : ℤ), hj, LaurentSeries.coeff_coe_powerSeries, zpow_natCast]
  have := hA (.single () j)
  rwa [Finsupp.degree_single] at this

theorem exists_conv_of_isAlgebraic {y : K⟦X⟧} (h : IsAlgebraic K[X] y) : ∃ r > 0, y ∈ conv r := by
  obtain ⟨C, -, hC⟩ := eisenstein_house h
  refine exists_mem_conv (C := C) fun α => ?_
  rw [Finsupp.unique_single α, Finsupp.degree_single]
  exact hC _

theorem two_le_order {σ : Type} {f : MvPowerSeries σ K} (h0 : constantCoeff f = 0) (h1 : ∀ i, coeff (.single i 1) f = 0) : 2 ≤ f.order := by
  refine nat_le_order (n := 2) fun α hα => ?_
  obtain h | h : α.degree = 0 ∨ α.degree = 1 := by omega
  · rwa [(Finsupp.degree_eq_zero_iff α).1 h]
  · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff α).1 h
    exact h1 i

end Abel

open Abel in
theorem AlmostIntegral.isAlgebraic {u : K⟦X⟧} (h : AlmostIntegral u) (hd : IsAlgebraic K[X] (PowerSeries.derivative u)) : IsAlgebraic K[X] u := by
  obtain ⟨O, hO⟩ := exists_isCurve hd
  obtain ⟨g, hg⟩ := hO.gaps
  obtain ⟨η, hη, fin⟩ := hO.finite
  obtain ⟨ρ, ρ0, ρ1, cη, cw⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ η ∈ conv ρ ∧ PowerSeries.derivative u ∈ conv ρ := by
    obtain ⟨a, a0, ha⟩ := exists_conv_of_isAlgebraic hη
    obtain ⟨b, b0, hb⟩ := exists_conv_of_isAlgebraic hd
    exact ⟨min 1 (min a b), by positivity, by simp, conv_anti (by simp) ha, conv_anti (by simp) hb⟩
  obtain ⟨r, r0, (hr : geom K (g + 1) ∈ _)⟩ := exists_inv_mem_conv (K := K) (σ := Fin (g + 1))
  obtain ⟨M, M0, hM⟩ := h
  obtain ⟨T, hT⟩ := exists_thin_le
  have hc : integral (PowerSeries.derivative u) (ev (pol X)) ∈ conv (σ := Fin (g + 1)) (ρ ^ (g + 1) * r) := by
    obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 cw (-1)
    refine mem_conv_of_weights ρ1 (b := newton K _) (sum_mem fun i _ => nsmul_mem (mul_mem (X_mem_conv i) hr) _) (v := (PowerSeries.coeff · u))
      (A := max (house (PowerSeries.coeff 0 u)) A) ?_ (coeff_integral u)
    rintro (_ | n)
    · simp
    refine le_max_of_le_right (le_trans ?_ (hA (n + 1)))
    rw [show (-1 + (n + 1 : ℕ) : ℤ) = n by omega, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative, mul_comm _ (n + 1 : K), ← Nat.cast_succ,
      house_nat_mul]
    gcongr
    exact le_mul_of_one_le_left (house_nonneg _) (by simp)
  have key := isAlgebraic_axis (i := 0) <| isAlgebraic_of_expanding (by positivity) hc (D := fun n => M ^ ((g + 2) * n) * thin ((g + 1) * n))
    (C := M ^ (g + 2) * T ^ (g + 1)) (fun n => ⟨mul_pos (by positivity) (thin_pos _), by rw [mul_pow, ← pow_mul, ← pow_mul]; gcongr; exact hT _⟩)
    (fun m n => by rw [mul_mul_mul_comm, mul_add, mul_add, pow_add]; exact mul_dvd_mul_left _ (thin_mul_dvd _ _))
    (fun α => by
      rw [coeff_integral, ← mul_assoc]
      obtain rfl | h0 := eq_or_ne α 0
      · simp [newton, isIntegral_zero]
      have := mt (Finsupp.degree_eq_zero_iff α).1 h0
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (wt_le α)
      obtain ⟨c, hc⟩ : M ^ (wt α + 1) * thin (wt α) ∣ M ^ ((g + 2) * α.degree) * thin ((g + 1) * α.degree) :=
        mul_dvd_mul (pow_dvd_pow _ (by grind)) (hj ▸ dvd_of_mul_right_dvd (thin_mul_dvd _ _))
      rw [hc, mul_comm _ c, Nat.cast_mul, mul_assoc (c : K)]
      exact ((isIntegral_natCast c).mul (hM _)).mul (isIntegral_newton α))
    fun m hm => by
      obtain ⟨μ, h0, h1, mem, eq⟩ := hO.exists_expanding (g := g + 1) (M := mero (ρ ^ (g + 1) * r)) (fun _ a b _ => mem_mero_of_mul a b)
        (fun i => conv_le_mero (X_mem_conv i)) (fun n hn => hg n (by omega)) hm (f' := tw (geom K _ ^ m))
        (by rw [ev_pol_X, ← map_pow, ← map_mul, ← mul_pow, mul_geom, one_pow, map_one]) fun f hf k => by
          obtain ⟨n, y, hy, rfl⟩ := fin f hf
          obtain ⟨A, hA⟩ := exists_house_coe_le ρ0 (Algebra.adjoin_le (S := conv ρ) (Set.pair_subset (X_mem_conv ()) cη) hy) (k - n)
          exact conv_le_mero (mem_conv_of_weights ρ1 (pow_mem hr m) hA fun α => by
            rw [coeff_co_tw, HahnSeries.coeff_single_mul, one_mul, add_sub_right_comm])
      exact ⟨μ, fun j => two_le_order (by simp [h0]) (h1 · j), mem, by rw [subst_integral h0, eq]; exact neg_mem (nsmul_mem (conv_le_mero hc) m)⟩
  convert key.add (isAlgebraic_algebraMap (Polynomial.C (PowerSeries.coeff 0 u))) using 1
  ext n
  simp only [map_add, PowerSeries.coeff_mk, coeff_integral, wt_single, coeff_newton_single]
  obtain _ | n := n <;> simp [PowerSeries.algebraMap_apply']

end PCurvatureTheory
