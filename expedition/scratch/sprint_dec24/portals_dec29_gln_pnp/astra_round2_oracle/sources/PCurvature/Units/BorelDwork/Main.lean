import PCurvature.Units.BorelDwork.RationalityCriterion
import Mathlib.NumberTheory.Padics.Complex

namespace PCurvatureTheory.Diag
open PowerSeries Rational
variable {p : ℕ} [Fact p.Prime]

theorem Rational.one_le_mul_norm (t : ℤ) (h : t ≠ 0) : 1 ≤ |(t : ℝ)| * ‖(t : ℂ_[p])‖ := by
  have := (Fact.out : p.Prime).pos
  rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (mod_cast h), Padic.valuation_intCast,
    zpow_neg, le_mul_inv_iff₀ (by positivity), one_mul]
  exact mod_cast Int.le_of_dvd (abs_pos.2 h) ((dvd_abs _ _).2 (padicValInt_dvd (p := p) t))

theorem Rational.regular {q d : ℕ} (q0 : (q : ℂ_[p]) ≠ 0) (q1 : ‖(q : ℂ_[p])‖ < 1) (hd : 0 < d) {B : ℝ} (hB : 1 ≤ B) (c : ℕ) {S : ℂ_[p]⟦X⟧}
    (h0 : Reg 0 S) (h : ∀ m, Size d (B ^ m) ((q ^ m * (q ^ m - 1)) ^ c * coeff m S)) {z : ℂ_[p]}
    (hz : ∀ k : ℕ, ¬IsIntegral ℤ (q ^ k * z⁻¹)) : Reg z S := by
  induction c generalizing S z with
  | zero =>
    simp only [pow_zero, one_mul] at h
    exact fatou hd h (fun h => hz 0 (by rw [pow_zero, one_mul]; convert h <;> exact Subsingleton.elim _ _)) (rational one_le_mul_norm hd hB h h0)
  | succ c ih =>
    have scale {S : ℂ_[p]⟦X⟧} (h : Reg 0 S) : Reg 0 (rescale (q : ℂ_[p]) S) := .rescale (by simpa) q0
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one q1).mul_const z).eventually
      (p := (Reg · S)) (by simpa using h0.eventually)).exists
    induction n generalizing z with
    | zero => simpa using hn
    | succ n step =>
      have inner := step (z := q * z) (fun k hk => hz k (by convert (isIntegral_natCast q).mul hk using 1; field_simp))
        (by rwa [← mul_assoc, ← pow_succ])
      have outer := ih (z := (q : ℂ_[p])⁻¹ * z) (scale ((scale h0).sub h0))
        (fun m => by convert h m using 1; simp only [coeff_rescale, map_sub, pow_succ]; ring)
        fun k hk => hz (k + 1) (by convert hk using 1; rw [mul_inv, inv_inv]; ring)
      simpa [rescale_rescale, q0] using (inner.rescale q0).sub (outer.rescale (inv_ne_zero q0))

theorem integral_of_zero {D : ℂ_[p]⟦X⟧} (hD : ∀ R : ℝ, 0 < R → ∃ b, ∀ m, ‖coeff m D‖ * R ^ m ≤ b) (h0 : constantCoeff D = 1)
    {s : ℕ → ℂ_[p]} (hs : derivative D = -(D * mk fun m => s (m + 1))) {n C : ℕ} (hn : 0 < n) {B : ℝ}
    (h : ∀ m > 0, ∃ (J : Type) (_ : Fintype J) (c : J → ℤ) (ζ : J → ℂ_[p]), ∑ i, |(c i : ℝ)| ≤ B ^ m ∧ (∀ i, ζ i ^ (2 * p) = 1) ∧
      (((p : ℂ_[p]) ^ n) ^ m * (((p : ℂ_[p]) ^ n) ^ m - 1)) ^ C * s m = ∑ i, c i * ζ i)
    {β : ℂ_[p]} (hβ : HasSum (fun m => coeff m D * β⁻¹ ^ m) 0) : ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * β) := by
  have hp : p.Prime := Fact.out
  have entire : Rational.Entire D := (Filter.eventually_gt_atTop 0).mono fun R hR =>
    (hD R hR).imp fun b hb m => (le_div_iff₀ (by positivity)).2 (hb m)
  have eq : D * (X * mk fun m => s (m + 1)) = -(X * derivative D) := by rw [hs]; ring
  obtain ⟨a, ha⟩ := entire.value 0
  by_contra! H
  refine Value.not_reg ⟨entire, hβ⟩ h0 eq (regular (q := p ^ n) (d := 2 * p) (by simp [hp.ne_zero]) ?_ (by simp [hp.pos])
    (le_max_left 1 |B|) C ⟨D, a, by simp [← ha.constantCoeff, h0], ha, ?_⟩ ?_ fun k => by simpa [pow_mul] using H (n * k))
  · rw [Nat.cast_pow, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one hn.ne'
  · simpa [eq] using (value_C 0 0).entire.sub ((value_X 0).entire.mul entire.derivative)
  · rintro (_ | m)
    · simpa using size_zero zero_le_one
    · rw [coeff_succ_X_mul, coeff_mk, Nat.cast_pow]
      exact Size.mono (h (m + 1) m.succ_pos) (by grw [le_abs_self (B ^ _), abs_pow]; gcongr; exact le_max_right _ _)

end PCurvatureTheory.Diag
