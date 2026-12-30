import PCurvature.Units.BorelDwork.Entire
import PCurvature.Units.BorelDwork.SiegelLiouville
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace PCurvatureTheory.Diag.Rational
open PowerSeries Filter Topology IsUltrametricDist Finset
variable {K : Type*} [NormedField K] {d : ℕ} {B : ℝ} {U : K⟦X⟧} {z : K}

theorem cancel_root (hd : 0 < d) (hU : ∀ m, Size d (B ^ m) (coeff m U)) (hz : ¬IsIntegral ℤ z⁻¹) {Q : Polynomial K}
    (h : ∀ᶠ m in atTop, coeff m ((X - C z) * ((Q : K⟦X⟧) * U)) = 0) : ∀ᶠ m in atTop, coeff m ((Q : K⟦X⟧) * U) = 0 := by
  have z0 : z ≠ 0 := by rintro rfl; simp [isIntegral_zero] at hz
  set M := Submodule.span ℤ (Set.range Q.coeff) * Submodule.span ℤ (Polynomial.nthRootsFinset d (1 : K) : Set K)
  have fg : M.FG := (Submodule.fg_span Q.finite_range_coeff).mul (Submodule.fg_span (finite_toSet _))
  have mem (m) : coeff m ((Q : K⟦X⟧) * U) ∈ M := by
    rw [coeff_mul]
    refine sum_mem fun i _ => Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ?_
    obtain ⟨J, _, c, ζ, -, hζ, e⟩ := hU i.2
    simp only [e, ← zsmul_eq_mul]
    exact sum_mem fun j _ => zsmul_mem (Submodule.subset_span ((Polynomial.mem_nthRootsFinset hd _).2 (hζ j))) _
  filter_upwards [eventually_forall_ge_atTop.2 h] with m hm
  by_contra h0
  have eq (k) : coeff (m + k) ((Q : K⟦X⟧) * U) = coeff m ((Q : K⟦X⟧) * U) * z⁻¹ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hm (m + k + 1) (by omega)
      rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, sub_eq_zero, ih] at this
      rw [pow_succ, ← mul_assoc, this, ← add_assoc]; field_simp
  refine hz (.of_mem_of_fg _ ((fg.map (LinearMap.mulLeft ℤ (coeff m ((Q : K⟦X⟧) * U))⁻¹)).of_le ?_) _ (Algebra.self_mem_adjoin_singleton ℤ _))
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro x hx
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
  exact ⟨_, mem (m + k), by simp [eq, h0]⟩

theorem fatou (hd : 0 < d) (hU : ∀ m, Size d (B ^ m) (coeff m U)) (hz : ¬IsIntegral ℤ z⁻¹)
    (h : ∃ P : Polynomial K, P ≠ 0 ∧ ∀ᶠ m in atTop, coeff m ((P : K⟦X⟧) * U) = 0) : Reg z U := by
  obtain ⟨P, h0, h⟩ := h
  obtain ⟨Q, eq, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h0 z
  have (e : ℕ) (h : ∀ᶠ m in atTop, coeff m ((((.X - .C z) ^ e * Q : Polynomial K) : K⟦X⟧) * U) = 0) : ∀ᶠ m in atTop, coeff m ((Q : K⟦X⟧) * U) = 0 := by
    induction e with
    | zero => simpa using h
    | succ e ih => exact ih (cancel_root hd hU hz (by simpa [pow_succ', mul_assoc] using h))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (this _ (eq ▸ h))
  refine ⟨_, _, mt Polynomial.dvd_iff_isRoot.2 hQ, value_coe z Q, ?_⟩
  convert (value_coe z (trunc N ((Q : K⟦X⟧) * U))).entire
  ext m
  simpa [coeff_trunc] using hN m

variable [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem rational (hK : ∀ t : ℤ, t ≠ 0 → 1 ≤ |(t : ℝ)| * ‖(t : K)‖) (hd : 0 < d) (hB : 1 ≤ B) (hU : ∀ m, Size d (B ^ m) (coeff m U))
    (h : Reg 0 U) : ∃ P : Polynomial K, P ≠ 0 ∧ ∀ᶠ m in atTop, coeff m ((P : K⟦X⟧) * U) = 0 := by
  obtain ⟨G, hG, hF⟩ : ∃ G, Value 0 1 G ∧ Entire (G * U) := by
    obtain ⟨G, a, ha, hG, hF⟩ := h
    exact ⟨_, inv_mul_cancel₀ ha ▸ (value_C 0 a⁻¹).mul hG, mul_assoc _ G U ▸ (value_C 0 a⁻¹).entire.mul hF⟩
  obtain ⟨D, -, siegel⟩ := siegel K hd
  obtain ⟨e, liouville⟩ := liouville hK hd
  set A := 2 * (2 * B * B)
  have hA : 2 ≤ A := by simp only [A]; nlinarith
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt one_pos (A ^ e)
  have δ1 : δ ≤ 1 := (le_mul_of_one_le_left δ0.le (one_le_pow₀ (by linarith))).trans hδ.le
  obtain ⟨L, L0, hL⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2
    ((hG.entire.eventually (pow_pos δ0 (D + 1))).and (hF.eventually (pow_pos δ0 (D + 1)))))).exists
  have size (j : ℕ) {m M} (h : m ≤ M) : Size d (B ^ M) (coeff m (X ^ j * U)) := by
    rw [coeff_X_pow_mul']
    split_ifs
    exacts [(hU _).mono (pow_le_pow_right₀ hB (by omega)), size_zero (by positivity)]
  obtain ⟨t, t0, hb, ht⟩ := siegel L L0 (B ^ (D * L + L)) (one_le_pow₀ hB) (fun i j => coeff (D * L + i) (X ^ (j : ℕ) * U))
    fun i j => size j (by omega)
  set P : Polynomial K := ∑ j : Fin (D * L), .C (t j : K) * .X ^ (j : ℕ)
  have co (f : K⟦X⟧) (m) : coeff m ((P : K⟦X⟧) * f) = ∑ j, (t j : K) * coeff m (X ^ (j : ℕ) * f) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp [-map_intCast, sum_mul, mul_assoc]
  have sizeP (m) := Size.sum fun j => (size_int (hb j)).mul (size j (le_refl m))
  simp only [← co] at sizeP
  refine ⟨P, fun h => t0 (funext fun j => ?_), eventually_atTop.2 ⟨D * L, fun M => ?_⟩⟩
  · simpa [h, coeff_X_pow, Fin.val_inj] using (co 1 j).symm
  induction M using Nat.strong_induction_on with | _ M ih
  intro hM
  rcases lt_or_ge M (D * L + L) with lt | ge
  · simpa only [← co, Nat.add_sub_cancel' hM] using ht ⟨M - D * L, by omega⟩
  have small {j} (hj : j < D * L) : (δ ^ (D + 1)) ^ (M - j) ≤ δ ^ M := by
    have := Nat.mul_le_mul_left D (show L ≤ M - j by omega)
    rw [← pow_mul, add_mul]
    exact pow_le_pow_of_le_one δ0.le δ1 (by omega)
  have eq : coeff M ((P : K⟦X⟧) * U) = coeff M ((P : K⟦X⟧) * (G * U)) + -∑ i ∈ range M, coeff i ((P : K⟦X⟧) * U) * coeff (M - i) G := by
    rw [mul_comm G, ← mul_assoc, coeff_mul M _ G, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp [hG.constantCoeff]
  have le : ‖coeff M ((P : K⟦X⟧) * U)‖ ≤ δ ^ M := by
    grw [eq, norm_add_le_max, norm_neg, co]
    refine max_le (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_)
      (norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_)
    · grw [norm_mul, norm_intCast_le_one, one_mul, coeff_X_pow_mul', ite_eq_left (by omega), (hL _ (by omega)).2, small j.2]
    rcases lt_or_ge j (D * L) with h | h
    · grw [norm_mul, (sizeP j).norm_le hd, one_mul, (hL _ (by omega)).1, small h]
    · rw [ih j (mem_range.1 hj) h, zero_mul, norm_zero]; positivity
  by_contra h0
  have hN : ((D * L : ℕ) : ℝ) ≤ 2 ^ M := mod_cast le_trans hM M.lt_two_pow_self.le
  have := liouville (A ^ M) (hA.trans (le_self_pow₀ (by linarith) (by omega))) _ h0 ((sizeP M).mono (by simp only [A, mul_pow]; gcongr))
  grw [le, pow_right_comm, ← mul_pow] at this
  exact this.not_gt (pow_lt_one₀ (by positivity) hδ (by omega))

end PCurvatureTheory.Diag.Rational
