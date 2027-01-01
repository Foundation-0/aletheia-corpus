import Ising.Shared.Pressure.BoundarySeries.Kernel

/-!
# Boundary series: the chord-counting estimate and decreasing-kernel domination

Let `c_i` be finitely many points of the unit circle whose averaged Poisson kernel is at most
`1` at every radius, `Σ_i (1 - ρ²) / ‖1 - ρ c_i‖² ≤ v` (`v` the number of points). Then

* (counting) at most `v t` of the chords `X_i = ‖1 - c_i‖` are `≤ t`, for every `t > 0`;
* (domination) `Σ_i h (X_i) ≤ v ∫₀¹ h` for every `h` decreasing on `(0, ∞)`: the `k`-th smallest
  chord is at least `k / v`, and the resulting Riemann sum is below the integral;
* (kernel) `Σ_i 1 / ‖1 - r c_i‖ ≤ v r^{-1/2} log (2 / (1 - r))` for `0 < r < 1`.
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- **Counting estimate.** If the Poisson kernels of finitely many points `c_i` of the unit
circle sum to at most their number `v` at every radius, then `#{i : ‖1 - c_i‖ ≤ t} ≤ v t`
for every `t > 0`. (Test radius `ρ = u²` with `u² + t u = 1`.) -/
theorem boundarySeries_count_le {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (hc : ∀ i ∈ s, ‖c i‖ = 1)
    (hP : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∑ i ∈ s, (1 - ρ ^ 2) / ‖1 - (ρ : ℂ) * c i‖ ^ 2 ≤ (s.card : ℝ))
    (t : ℝ) (ht : 0 < t) :
    ((s.filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤ s.card * t := by
  classical
  set q : ℝ := Real.sqrt (t ^ 2 + 4) with hq
  have hq2 : q ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqt : t < q := by nlinarith
  have hqt2 : q < t + 2 := by nlinarith
  set u : ℝ := (q - t) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have hut : u ^ 2 + t * u = 1 := by rw [hu]; nlinarith
  have hρ0 : 0 < u ^ 2 := by positivity
  have hρ1 : u ^ 2 < 1 := by nlinarith
  have hpos : ∀ i ∈ s, 0 < ‖1 - ((u ^ 2 : ℝ) : ℂ) * c i‖ ^ 2 := by
    intro i hi
    rw [boundarySeries_norm_sq_one_sub_mul (hc i hi)]
    have : 0 < (1 - u ^ 2) ^ 2 := pow_pos (by linarith) 2
    positivity
  have hterm : ∀ i ∈ s.filter fun i ↦ ‖1 - c i‖ ≤ t,
      1 / t ≤ (1 - (u ^ 2) ^ 2) / ‖1 - ((u ^ 2 : ℝ) : ℂ) * c i‖ ^ 2 := by
    intro i hi
    obtain ⟨his, hit⟩ := Finset.mem_filter.mp hi
    rw [le_div_iff₀ (hpos i his), boundarySeries_norm_sq_one_sub_mul (hc i his)]
    have hX : ‖1 - c i‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hit 2
    have h1 : 1 - u ^ 2 = t * u := by linarith
    have h2 : u ^ 2 * ‖1 - c i‖ ^ 2 ≤ u ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hX hρ0.le
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ ht]
    have h3 : 1 - (u ^ 2) ^ 2 = t * u * (1 + u ^ 2) := by
      rw [← h1]
      ring
    rw [h3]
    nlinarith [mul_pos ht hu0, sq_nonneg (1 - u), mul_pos (mul_pos ht ht) hu0]
  have hsum := (Finset.sum_le_sum hterm).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) fun i hi _ ↦
      div_nonneg (by nlinarith) (hpos i hi).le).trans (hP (u ^ 2) hρ0 hρ1))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ ht] at hsum
  exact hsum

/-- **Sorted comparison.** If at most `a t` of the positive numbers `X_i` are `≤ t` for every
`t > 0`, then the `k`-th smallest is at least `k / a`; hence for `h` decreasing on `(0, ∞)`,
`Σ_i h (X_i) ≤ Σ_{k=1}^{n} h (k / a)`, `n` the number of points. -/
theorem boundarySeries_sum_le_sum_grid {ι : Type*} (s : Finset ι) (X : ι → ℝ) (a : ℝ)
    (ha : 0 < a) (hpos : ∀ i ∈ s, 0 < X i)
    (hcount : ∀ t : ℝ, 0 < t → ((s.filter fun i ↦ X i ≤ t).card : ℝ) ≤ a * t)
    (h : ℝ → ℝ) (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → h y ≤ h x) :
    ∑ i ∈ s, h (X i) ≤ ∑ k ∈ Finset.range s.card, h (((k : ℝ) + 1) / a) := by
  classical
  revert hpos hcount
  refine Finset.induction_on_max_value X s ?_ ?_
  · intro _ _
    simp
  · intro i s his hmax ih hpos hcount
    have hpos' : ∀ j ∈ s, 0 < X j := fun j hj ↦ hpos j (Finset.mem_insert_of_mem hj)
    have hcount' : ∀ t : ℝ, 0 < t → ((s.filter fun j ↦ X j ≤ t).card : ℝ) ≤ a * t :=
      fun t ht ↦ le_trans (by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_insert i s))) (hcount t ht)
    have hi := hcount (X i) (hpos i (Finset.mem_insert_self i s))
    have hall : (insert i s).filter (fun j ↦ X j ≤ X i) = insert i s := by
      refine Finset.filter_true_of_mem fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact hmax j hj
    rw [hall, Finset.card_insert_of_notMem his] at hi
    rw [Finset.sum_insert his, Finset.card_insert_of_notMem his, Finset.sum_range_succ,
      add_comm]
    refine add_le_add (ih hpos' hcount') (hanti _ _ (by positivity) ?_)
    rw [div_le_iff₀ ha]
    push_cast at hi
    linarith

/-- **Riemann sum of a decreasing function.** If `h` is decreasing on `(0, ∞)` and integrable
on `[0, 1]`, then `Σ_{k=1}^{v} h (k / v) ≤ v ∫₀¹ h`. -/
theorem boundarySeries_sum_grid_le_integral (h : ℝ → ℝ)
    (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → h y ≤ h x)
    (hint : IntervalIntegrable h volume 0 1) (v : ℕ) (hv : 1 ≤ v) :
    ∑ k ∈ Finset.range v, h (((k : ℝ) + 1) / v) ≤ v * ∫ x in (0 : ℝ)..1, h x := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  have hsub : ∀ k < v, IntervalIntegrable h volume ((k : ℝ) / v) (((k + 1 : ℕ) : ℝ) / v) := by
    intro k hk
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≤ v := by exact_mod_cast hk
    have hle : (k : ℝ) / v ≤ ((k + 1 : ℕ) : ℝ) / v := by
      gcongr
      exact_mod_cast Nat.le_succ k
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (by positivity) ((div_le_one hv0).2 hk1)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := h) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / v) (n := v) hsub
  simp only [Nat.cast_zero, zero_div, div_self hv0.ne'] at hadj
  rw [← hadj, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  have hle : (k : ℝ) / v ≤ ((k + 1 : ℕ) : ℝ) / v := by
    gcongr
    exact_mod_cast Nat.le_succ k
  have hconst : ∫ _ in (k : ℝ) / v..((k + 1 : ℕ) : ℝ) / v, h (((k : ℝ) + 1) / v) =
      h (((k : ℝ) + 1) / v) / v := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hle intervalIntegrable_const
    (hsub k hk') (fun x hx ↦ hanti x _ (lt_of_le_of_lt (by positivity) hx.1) (by
      have := hx.2.le
      push_cast at this
      exact this))
  rw [hconst] at hmono
  calc h (((k : ℝ) + 1) / v) = v * (h (((k : ℝ) + 1) / v) / v) := by field_simp
    _ ≤ v * ∫ x in (k : ℝ) / v..((k + 1 : ℕ) : ℝ) / v, h x :=
        mul_le_mul_of_nonneg_left hmono hv0.le

/-- **Decreasing-kernel domination.** If at most `v t` of the `v` positive numbers `X_i` are
`≤ t` for every `t > 0`, and `h` is decreasing on `(0, ∞)` and integrable on `[0, 1]`, then
`Σ_i h (X_i) ≤ v ∫₀¹ h`. -/
theorem boundarySeries_sum_le_integral {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → ℝ) (hpos : ∀ i ∈ s, 0 < X i)
    (hcount : ∀ t : ℝ, 0 < t → ((s.filter fun i ↦ X i ≤ t).card : ℝ) ≤ s.card * t)
    (h : ℝ → ℝ) (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → h y ≤ h x)
    (hint : IntervalIntegrable h volume 0 1) :
    ∑ i ∈ s, h (X i) ≤ s.card * ∫ x in (0 : ℝ)..1, h x :=
  (boundarySeries_sum_le_sum_grid s X s.card (by exact_mod_cast hs.card_pos) hpos hcount h
    hanti).trans (boundarySeries_sum_grid_le_integral h hanti hint s.card hs.card_pos)

/-- `∫₀¹ dx / √((1 - r)² + r x²) ≤ r^{-1/2} log (2 / (1 - r))` for `0 < r < 1` (the integral is
`r^{-1/2} log ((√r + √(1 - r + r²)) / (1 - r))`). -/
theorem boundarySeries_integral_inv_sqrt_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ x in (0 : ℝ)..1, 1 / Real.sqrt ((1 - r) ^ 2 + r * x ^ 2) ≤
      Real.log (2 / (1 - r)) / Real.sqrt r := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hsr2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  have hin : ∀ x : ℝ, 0 < (1 - r) ^ 2 + r * x ^ 2 := fun x ↦
    add_pos_of_pos_of_nonneg (pow_pos h1r 2) (by positivity)
  set w : ℝ → ℝ := fun x ↦ Real.sqrt ((1 - r) ^ 2 + r * x ^ 2) with hw
  have hw0 : ∀ x, 0 < w x := fun x ↦ Real.sqrt_pos.2 (hin x)
  have hw2 : ∀ x, w x * w x = (1 - r) ^ 2 + r * x ^ 2 := fun x ↦ Real.mul_self_sqrt (hin x).le
  have hgt : ∀ x, 0 < Real.sqrt r * x + w x := by
    intro x
    have : (Real.sqrt r * x) ^ 2 < w x ^ 2 := by
      rw [mul_pow, sq (Real.sqrt r), hsr2, sq (w x), hw2]
      linarith [pow_pos h1r 2]
    nlinarith [abs_lt_of_sq_lt_sq this (hw0 x).le, neg_abs_le (Real.sqrt r * x)]
  have hdw : ∀ x, HasDerivAt w (r * x / w x) x := by
    intro x
    have h0 : HasDerivAt (fun y : ℝ ↦ (1 - r) ^ 2 + r * y ^ 2) (r * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul r).const_add ((1 - r) ^ 2)
    have := h0.sqrt (hin x).ne'
    convert this using 1
    have := (hw0 x).ne'
    simp only [hw] at this ⊢
    field_simp
  have hdG : ∀ x, HasDerivAt
      (fun y ↦ Real.log (Real.sqrt r * y + w y) / Real.sqrt r) (1 / w x) x := by
    intro x
    have h0 : HasDerivAt (fun y ↦ Real.sqrt r * y + w y)
        (Real.sqrt r * 1 + r * x / w x) x :=
      ((hasDerivAt_id' x).const_mul (Real.sqrt r)).fun_add (hdw x)
    have := (h0.log (hgt x).ne').div_const (Real.sqrt r)
    convert this using 1
    have h1 := (hw0 x).ne'
    have h2 := (hgt x).ne'
    field_simp
    linear_combination x * hsr2
  have hcont : Continuous fun x ↦ 1 / w x :=
    continuous_const.div (by fun_prop) fun x ↦ (hw0 x).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ ↦ hdG x) (hcont.intervalIntegrable 0 1)
  have hw00 : w 0 = 1 - r := by
    simp only [hw]
    rw [show (1 - r) ^ 2 + r * (0 : ℝ) ^ 2 = (1 - r) ^ 2 by ring, Real.sqrt_sq h1r.le]
  have hw1 : w 1 ≤ 1 := by
    simp only [hw]
    rw [Real.sqrt_le_one]
    nlinarith
  have hs1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 hr1.le
  rw [hint]
  simp only [mul_zero, zero_add, mul_one]
  rw [hw00, ← sub_div, Real.log_div two_ne_zero h1r.ne']
  refine div_le_div_of_nonneg_right ?_ hsr.le
  have := Real.log_le_log (hgt 1) (show Real.sqrt r * 1 + w 1 ≤ 2 by linarith)
  rw [mul_one] at this
  linarith

/-- **Kernel estimate.** If the chords `‖1 - c_i‖` of `v` points of the unit circle obey the
counting estimate, then `Σ_i 1 / ‖1 - r c_i‖ ≤ v r^{-1/2} log (2 / (1 - r))` for `0 < r < 1`. -/
theorem boundarySeries_sum_inv_norm_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → ℂ)
    (hc : ∀ i ∈ s, ‖c i‖ = 1) (hc1 : ∀ i ∈ s, c i ≠ 1)
    (hcount : ∀ t : ℝ, 0 < t → ((s.filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤ s.card * t)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ i ∈ s, 1 / ‖1 - (r : ℂ) * c i‖ ≤
      s.card * (Real.log (2 / (1 - r)) / Real.sqrt r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hin : ∀ x : ℝ, 0 < (1 - r) ^ 2 + r * x ^ 2 := fun x ↦
    add_pos_of_pos_of_nonneg (pow_pos h1r 2) (by positivity)
  set h : ℝ → ℝ := fun x ↦ 1 / Real.sqrt ((1 - r) ^ 2 + r * x ^ 2) with hh
  have hterm : ∀ i ∈ s, 1 / ‖1 - (r : ℂ) * c i‖ = h ‖1 - c i‖ := by
    intro i hi
    rw [hh]
    simp only
    rw [← boundarySeries_norm_sq_one_sub_mul (hc i hi), Real.sqrt_sq (norm_nonneg _)]
  have hanti : ∀ x y : ℝ, 0 < x → x ≤ y → h y ≤ h x := by
    intro x y hx hxy
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (hin x)) (Real.sqrt_le_sqrt ?_)
    have : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
    nlinarith
  have hcont : Continuous h :=
    continuous_const.div (by fun_prop) fun x ↦ (Real.sqrt_pos.2 (hin x)).ne'
  have hpos : ∀ i ∈ s, 0 < ‖1 - c i‖ := fun i hi ↦
    norm_pos_iff.2 (sub_ne_zero.2 (hc1 i hi).symm)
  rw [Finset.sum_congr rfl hterm]
  exact (boundarySeries_sum_le_integral s hs _ hpos hcount h hanti
    (hcont.intervalIntegrable 0 1)).trans
      (mul_le_mul_of_nonneg_left (boundarySeries_integral_inv_sqrt_le hr0 hr1)
        (Nat.cast_nonneg _))

end Ising3D
