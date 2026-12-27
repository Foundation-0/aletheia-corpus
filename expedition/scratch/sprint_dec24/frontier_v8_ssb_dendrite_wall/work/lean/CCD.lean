import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset

/-- Pointwise sign lemma behind the pressure ceiling.  `J` is the current as a function of drive,
`d ≥ 0` the drive of the comparison state, `u` and `v` the excess of potential and of pressure. -/
theorem wall_term_nonpos {J : ℝ → ℝ} (hJ : Monotone J) (h0 : J 0 = 0) {d u v : ℝ} (hd : 0 ≤ d) :
    J (d + u - v) * (max v 0 - max u 0) - J d * max v 0 ≤ 0 := by
  have hJd : 0 ≤ J d := h0 ▸ hJ hd
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right hv]
    rcases le_total u 0 with hu | hu
    · simp [max_eq_right hu]
    · rw [max_eq_left hu]
      have : 0 ≤ J (d + u - v) := h0 ▸ hJ (by linarith)
      nlinarith
  · rw [max_eq_left hv]
    rcases le_total u v with huv | huv
    · have h1 : J (d + u - v) ≤ J d := hJ (by linarith)
      have h2 : 0 ≤ v - max u 0 := by
        rcases le_total u 0 with hu | hu
        · rw [max_eq_right hu]; linarith
        · rw [max_eq_left hu]; linarith
      have h3 : 0 ≤ max u 0 := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h1 h2, mul_nonneg hJd h3]
    · have h1 : 0 ≤ J (d + u - v) := h0 ▸ hJ (by linarith)
      have h2 : max u 0 = u := max_eq_left (le_trans hv huv)
      rw [h2]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 huv), mul_nonneg hJd hv]

/-- Pulsing a rigid flaw: `g i` is the pressure gradient in phase `i`, `w i` its share of the period.
If the gradient never exceeds the steady value `G`, the flaw cannot pass the steady flux. -/
theorem pulse_peak {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (G p : ℝ) (hp : 0 < p) (hG : 0 ≤ G)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hflux : ∑ i ∈ s, w i * g i ^ p = G ^ p) : ∃ i ∈ s, G ≤ g i := by
  by_contra h
  push_neg at h
  have hne : ∃ i ∈ s, 0 < w i := by
    by_contra hc
    push_neg at hc
    have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos hc
    linarith
  obtain ⟨k, hk, hwk⟩ := hne
  have : ∑ i ∈ s, w i * g i ^ p < ∑ i ∈ s, w i * G ^ p :=
    Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg i hi) (h i hi).le hp.le) (hw i hi))
      ⟨k, hk, mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hg k hk) (h k hk) hp) hwk⟩
  rw [← Finset.sum_mul, hs, one_mul, hflux] at this
  exact lt_irrefl _ this

/-- The time average of the gradient is never above the steady gradient. -/
theorem pulse_mean {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (G p : ℝ) (hp : 1 ≤ p) (hG : 0 ≤ G)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hflux : ∑ i ∈ s, w i * g i ^ p = G ^ p) : ∑ i ∈ s, w i * g i ≤ G := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow s w g hw hs hg hp
  rw [hflux] at h
  exact (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hg i hi)) hG
    (by linarith)).1 h

/-- Weak duality: any nonnegative weighting `μ` of depths with `∑ μ h ≤ c` bounds the impulse of every
compression `σ ≥ 0` that supplies the demanded shielding. -/
theorem skin_lower_bound {ι κ : Type*} (X : Finset ι) (A : Finset κ) (h : κ → ι → ℝ) (c σ : ι → ℝ)
    (D μ : κ → ℝ) (hσ : ∀ x ∈ X, 0 ≤ σ x) (hμ : ∀ a ∈ A, 0 ≤ μ a)
    (feas : ∀ a ∈ A, D a ≤ ∑ x ∈ X, h a x * σ x) (dual : ∀ x ∈ X, ∑ a ∈ A, μ a * h a x ≤ c x) :
    ∑ a ∈ A, μ a * D a ≤ ∑ x ∈ X, c x * σ x := by
  calc ∑ a ∈ A, μ a * D a ≤ ∑ a ∈ A, μ a * ∑ x ∈ X, h a x * σ x :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (feas a ha) (hμ a ha)
    _ = ∑ x ∈ X, (∑ a ∈ A, μ a * h a x) * σ x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ x ∈ X, c x * σ x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (dual x hx) (hσ x hx)

/-- Two skins of area `S` on a plate of thickness `H` need the interior tension `2S/(H-2d)`. -/
theorem plate_balance {S H d T : ℝ} (h : 2 * d < H) : 2 * S - T * (H - 2 * d) = 0 ↔ T = 2 * S / (H - 2 * d) := by
  have : H - 2 * d ≠ 0 := by linarith
  constructor
  · intro e; field_simp; linarith
  · intro e; subst e; field_simp; ring

/-- Taking turns: two sites with square-law flow keep the average flux but lower the summed gradient. -/
theorem taking_turns : (Real.sqrt 2 ^ 2 + 0 ^ 2) / 2 = (1 : ℝ) ^ 2 ∧ Real.sqrt 2 + 0 < (1 : ℝ) + 1 := by
  constructor
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · have : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

#print axioms wall_term_nonpos
#print axioms pulse_peak
#print axioms pulse_mean
#print axioms skin_lower_bound
#print axioms plate_balance
#print axioms taking_turns
