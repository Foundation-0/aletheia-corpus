import Conjectures.DukesSignedInvolutions.Fourier
import Conjectures.DukesSignedInvolutions.ErrorCore

/-!
# The two error integrals

`errorBound` proves `ErrorBound n` for every `n ≥ 161`.  Near zero the alternating-sign
majorant is bounded by induction with a Gaussian factor (`altM_le`); away from zero both
majorants are bounded by `uM`, which loses a fixed factor at every large rank (`uM_le`).
-/

namespace DukesSignedInvolutions

open Finset Real intervalIntegral

/-! ### The ratio of consecutive totals -/

lemma total_pos (n : ℕ) : (0:ℝ) < total n := by
  have : ∀ n, 0 < total n ∧ 0 < total (n+1) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [total]; omega
  exact_mod_cast (this n).1

lemma total_cast (k : ℕ) :
    (total (k+2) : ℝ) = 2 * total (k+1) + 2*((k:ℝ)+1) * total k := by
  rw [total]; push_cast; ring

/-- `total (k+1) / total k` lies between `1 + √(2k+1)` and `1 + √(2k+3)`. -/
lemma ratio_bounds (k : ℕ) :
    (1 + √(2*(k:ℝ)+1)) * total k ≤ total (k+1) ∧
    (total (k+1) : ℝ) ≤ (1 + √(2*(k:ℝ)+3)) * total k := by
  induction k with
  | zero =>
    have h : (1:ℝ) ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
    simp [total]
    constructor <;> linarith
  | succ k ih =>
    have hT := total_pos k
    have hT1 := total_pos (k+1)
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [show k+1+1 = k+2 from rfl, total_cast, Nat.cast_add, Nat.cast_one,
      show 2*((k:ℝ)+1)+1 = 2*k+3 by ring, show 2*((k:ℝ)+1)+3 = 2*k+5 by ring]
    set a := √(2*(k:ℝ)+1) with ha
    set c := √(2*(k:ℝ)+3) with hc
    set d := √(2*(k:ℝ)+5) with hd
    have ha2 : a^2 = 2*k+1 := sq_sqrt (by positivity)
    have hc2 : c^2 = 2*k+3 := sq_sqrt (by positivity)
    have ha0 : 0 ≤ a := sqrt_nonneg _
    have hc0 : 0 ≤ c := sqrt_nonneg _
    obtain ⟨lo, hi⟩ := ih
    constructor
    · have h1 : (c-1) * total (k+1) ≤ 2*((k:ℝ)+1) * total k := by
        have h2 : (0:ℝ) ≤ c - 1 := by
          have : 1 ≤ c := by
            rw [hc, Real.le_sqrt (by norm_num) (by positivity)]; linarith
          linarith
        have := mul_le_mul_of_nonneg_left hi h2
        have e : (c-1) * ((1+c) * total k) = 2*((k:ℝ)+1) * total k := by
          linear_combination (total k : ℝ) * hc2
        linarith
      linarith
    · have h3 : 2*((k:ℝ)+1) ≤ (d-1) * (1+a) := by
        have h4 : a + 2/(a+1) ≤ d := by
          rw [hd, Real.le_sqrt (by positivity) (by positivity)]
          have : a+1 ≠ 0 := by positivity
          have e : (2*(k:ℝ)+5) - (a + 2/(a+1))^2 = 4*a/(a+1)^2 := by
            rw [show 2*(k:ℝ)+5 = a^2+4 by rw [ha2]; ring]
            field_simp
            ring
          have : 0 ≤ 4*a/(a+1)^2 := by positivity
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1+a by positivity)
        have e : (a + 2/(a+1)) * (1+a) = a^2 + a + 2 := by
          have : a+1 ≠ 0 := by positivity
          field_simp
          ring
        nlinarith only [h5, e, ha2]
      have h6 : 2*((k:ℝ)+1) * total k ≤ (d-1) * total (k+1) := by
        have h7 : 0 ≤ d - 1 := by
          have : 1 ≤ d := by
            rw [hd, Real.le_sqrt (by norm_num) (by positivity)]; linarith
          linarith
        have h8 := mul_le_mul_of_nonneg_right h3 hT.le
        have h9 := mul_le_mul_of_nonneg_left lo h7
        rw [mul_assoc (d-1)] at h8
        exact h8.trans h9
      linarith

/-! ### The majorant of the alternating-sign sum near zero -/

lemma cos_le_exp_half_sq (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π/2) : cos x ≤ exp (-x^2/2) := by
  have key : AntitoneOn (fun y => cos y * exp (y^2/2)) (Set.Icc 0 (π/2)) := by
    have hd : ∀ y : ℝ, HasDerivAt (fun y => cos y * exp (y^2/2))
        (-sin y * exp (y^2/2) + cos y * (exp (y^2/2) * y)) y := by
      intro y
      have h2 : HasDerivAt (fun y : ℝ => y^2/2) y y := by
        refine ((hasDerivAt_pow 2 y).div_const 2).congr_deriv ?_
        push_cast; ring
      exact (hasDerivAt_cos y).mul h2.exp
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    obtain ⟨y0, y1⟩ := hy
    have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], y1⟩
    have ht := le_tan y0.le y1
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    rw [(hd y).deriv]
    have := mul_le_mul_of_nonneg_right ht (exp_pos (y^2/2)).le
    linarith
  have h := key (Set.left_mem_Icc.mpr (by positivity)) ⟨h0, h1⟩ h0
  simp only [cos_zero, one_mul] at h
  have e : exp (-x^2/2) = 1 / exp (x^2/2) := by
    rw [one_div, ← exp_neg]; ring_nf
  rw [e, le_div_iff₀ (exp_pos _)]
  simpa using h

/-- The quadratic decay rate. -/
noncomputable def sg (k : ℕ) : ℝ := ((k - 5 : ℕ) : ℝ)^3 / 12

/-- The exponent in the bound for `altM`. -/
noncomputable def ex (θ : ℝ) (k : ℕ) : ℝ := 6/5 * (√k - θ * (k * √k) / 2) + θ^2 * sg k

lemma sg_diff1 (k : ℕ) (hk : 1 ≤ k) : sg (k+1) - sg k ≤ (k:ℝ)^2/4 := by
  unfold sg
  rcases lt_or_ge k 5 with h | h
  · rw [show k + 1 - 5 = 0 by omega, show k - 5 = 0 by omega]; simp; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+5 := ⟨k-5, by omega⟩
    rw [show j+5+1-5 = j+1 by omega, show j+5-5 = j by omega]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    push_cast
    nlinarith

lemma sg_diff2 (k : ℕ) : sg (k+2) - sg k ≤ (k:ℝ)^2/2 := by
  unfold sg
  rcases lt_or_ge k 5 with h | h
  · rw [show k - 5 = 0 by omega]
    interval_cases k <;> norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j+5 := ⟨k-5, by omega⟩
    rw [show j+5+2-5 = j+2 by omega, show j+5-5 = j by omega]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg _
    push_cast
    nlinarith

/-- The induction step from ranks `k`, `k+1` to rank `k+2`, for `k ≥ 3`. -/
lemma step_alt (θ : ℝ) (k : ℕ) (hk : 3 ≤ k) (h0 : 0 ≤ θ) (hθ : ((k:ℝ)+1) * θ ≤ 3/2) :
    2*(total (k+1) : ℝ) * sin (((k:ℝ)+1)*θ) * exp (ex θ (k+2) - ex θ (k+1)) +
      2*((k:ℝ)+1) * total k * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2) ≤ total (k+2) := by
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  set m : ℝ := √((k:ℝ)+1) with hm
  have hm2 : m^2 = k+1 := sq_sqrt (by positivity)
  have hm1 : (2 : ℝ) ≤ m := by
    rw [hm, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hm0 : 0 < m := by linarith
  set t : ℝ := 1/m with ht
  set u : ℝ := ((k:ℝ)+1)*θ with hu
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1/2 := by
    rw [ht, div_le_iff₀ hm0]; linarith
  have hu0 : 0 ≤ u := by positivity
  have hmt : m * t = 1 := by rw [ht]; field_simp
  set p : ℝ := 2*(total (k+1) : ℝ) / total (k+2) with hp
  have hT := total_pos (k+2)
  have hT1 := total_pos (k+1)
  have hT0 := total_pos k
  -- bounds for p
  have lo := (ratio_bounds (k+1)).1
  rw [show k+1+1 = k+2 from rfl] at lo
  have elo : 2*(((k+1 : ℕ)):ℝ)+1 = 2*m^2+1 := by rw [hm2]; push_cast; ring
  rw [elo] at lo
  have s1 : m * (1414/1000) ≤ √(2*m^2+1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [sq_nonneg m]
  have hup : (total (k+2) : ℝ) ≤ (1415/1000*m + 138/100) * total (k+1) := by
    have lok := (ratio_bounds k).1
    set c : ℝ := √(2*(k:ℝ)+1) with hc
    have hc2 : c^2 = 2*m^2 - 1 := by
      rw [hc, sq_sqrt (by positivity), hm2]; ring
    have hc0 : 0 ≤ c := sqrt_nonneg _
    have c1 : c ≤ 1415/1000*m := by
      have : c^2 ≤ (1415/1000*m)^2 := by nlinarith only [hc2, sq_nonneg m]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) this
    have c2 : 132/100*m ≤ c := by
      have : (132/100*m)^2 ≤ c^2 := by nlinarith only [hc2, hm1]
      exact le_of_pow_le_pow_left₀ two_ne_zero hc0 this
    have key : 2 + 2*c + 2*m^2 ≤ (1415/1000*m + 138/100) * (1 + c) := by
      have w : 1 ≤ (1415/1000*m - c) * (283/100*m) := by
        have h1 : (1415/1000*m - c) * (1415/1000*m + c) = (1415/1000*m)^2 - c^2 := by ring
        have h2 : (1415/1000*m - c) * (1415/1000*m + c) ≤
            (1415/1000*m - c) * (283/100*m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith only [h1, h2, hc2, sq_nonneg m]
      have w0 : 0 ≤ 1415/1000*m - c := by linarith
      have h3 : 132/100*m + 62/100 ≤ (1415/1000*m - c) * (283/100*m) * (c + 62/100) := by
        have h8 := mul_le_mul_of_nonneg_right w (show 0 ≤ c + 62/100 by linarith)
        linarith only [h8, c2]
      have h9 : 0 ≤ (283/100*m) * ((1415/1000*m - c) * (c + 62/100) +
          (1415/1000 - 62/100*(1415/1000))*m - 162/100) := by
        have h10 : 0 ≤ (m - 2) * (15/10*m - 2/10) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [h3, h10, hm1]
      have h11 := nonneg_of_mul_nonneg_right h9 (show 0 < 283/100*m by positivity)
      nlinarith only [h11, hc2]
    have h4 : (total k : ℝ) * (1 + c) ≤ total (k+1) := by linarith only [lok]
    have h5 : (total (k+2) : ℝ) * (1+c) ≤ (2 + 2*c + 2*m^2) * total (k+1) := by
      have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 2*((k:ℝ)+1) by positivity)
      rw [total_cast]
      rw [show 2*m^2 = 2*((k:ℝ)+1) by rw [hm2]]
      linear_combination this
    have h6 := h5.trans (mul_le_mul_of_nonneg_right key hT1.le)
    have h7 : (total (k+2) : ℝ) * (1+c) ≤
        ((1415/1000*m + 138/100) * total (k+1)) * (1+c) := h6.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p := by
    have e : 2*t/(1415/1000 + 138/100*t) = 2/(1415/1000*m + 138/100) := by
      rw [ht]; field_simp
    rw [e, hp, div_le_div_iff₀ (by positivity) hT]
    linarith only [hup]
  have hp1 : p ≤ 2*t/(1414/1000 + t) := by
    have e : 2*t/(1414/1000 + t) = 2/(1414/1000*m + 1) := by
      rw [ht]; field_simp
    rw [e, hp, div_le_div_iff₀ hT (by positivity)]
    have : (1414/1000*m + 1) * total (k+1) ≤ (total (k+2):ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) hT1.le) lo
    linarith
  -- square roots of the neighbouring ranks
  set r2 : ℝ := √((k:ℝ)+2) with hr2
  set r0 : ℝ := √(k:ℝ) with hr0
  have hr22 : r2^2 = k+2 := sq_sqrt (by positivity)
  have hr02 : r0^2 = k := sq_sqrt (by positivity)
  have hr20 : 0 ≤ r2 := sqrt_nonneg _
  have hr00 : 0 ≤ r0 := sqrt_nonneg _
  have hmr2 : m ≤ r2 := sqrt_le_sqrt (by linarith)
  have hr0m : r0 ≤ m := sqrt_le_sqrt (by linarith)
  have d1 : r2 - m ≤ t/2 := by
    have h : (r2 - m) * (r2 + m) = 1 := by linear_combination hr22 - hm2
    have h2 : (r2 - m) * (2*m) ≤ 1 := by
      rw [← h]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [ht, div_div, le_div_iff₀ (by positivity)]
    linarith
  have d2 : 3/2 * m ≤ (k+2)*r2 - (k+1)*m := by
    have e1 : ((k:ℝ)+2)*r2 = r2^3 := by rw [← hr22]; ring
    have e2 : ((k:ℝ)+1)*m = m^3 := by rw [← hm2]; ring
    rw [e1, e2]
    have h : (r2 - m) * (r2 + m) = 1 := by linear_combination hr22 - hm2
    have h2 : 0 ≤ (r2 - m)^2 * (2*r2 + m) := mul_nonneg (sq_nonneg _) (by linarith)
    have e3 : 2*(r2^3 - m^3) - 3*m = (r2 - m)^2 * (2*r2 + m) := by
      linear_combination (3*m) * h
    have := mul_nonneg (sq_nonneg (r2-m)) (show 0 ≤ 2*r2+m by linarith)
    linarith
  have hs : r2 + r0 ≤ 2*m := by
    nlinarith only [hr22, hr02, hm2, sq_nonneg (r2 - r0), hr20, hr00, hm0]
  have hs' : 1983/1000 * m ≤ r2 + r0 := by
    have h1 : (1983/1000 * m)^2 ≤ (r2 + r0)^2 := by
      have h3 : 9662/10000 * m^2 ≤ r2 * r0 := by
        have h4 : (9662/10000 * m^2)^2 ≤ (r2 * r0)^2 := by
          rw [mul_pow r2, hr22, hr02, hm2]
          nlinarith only [hkr]
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr20 hr00) h4
      nlinarith only [h3, hr22, hr02, hm2, sq_nonneg m]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1
  have d3 : (r2 - r0) * (r2 + r0) = 2 := by linear_combination hr22 - hr02
  have d4 : 3/2 * (r2 + r0) ≤ (k+2)*r2 - k*r0 := by
    have e1 : ((k:ℝ)+2)*r2 = r2^3 := by rw [← hr22]; ring
    have e2 : (k:ℝ)*r0 = r0^3 := by rw [← hr02]; ring
    rw [e1, e2]
    have e3 : 2*(r2^3 - r0^3) - 3*(r2+r0) = (r2 - r0)^2 * ((r2 - r0)/2) := by
      linear_combination (3/2*(r2+r0)) * d3
    have := mul_nonneg (sq_nonneg (r2-r0)) (show 0 ≤ (r2-r0)/2 by linarith)
    linarith
  have htu : θ * m = u * t := by
    have : u = m^2 * θ := by rw [hu, hm2]
    rw [this]; linear_combination (-(θ*m)) * hmt
  have hθ2 : θ^2 * ((k:ℝ)+1)^2 = u^2 := by rw [hu]; ring
  have en2 : (((k+2 : ℕ)):ℝ) = k+2 := by push_cast; ring
  have en1 : (((k+1 : ℕ)):ℝ) = k+1 := by push_cast; ring
  have X1 : ex θ (k+2) - ex θ (k+1) ≤ (3/5 - 9*u/10)*t + u^2/4 := by
    have hS := sg_diff1 (k+1) (by omega)
    rw [show k+1+1 = k+2 from rfl, en1] at hS
    have h1 := mul_le_mul_of_nonneg_left hS (sq_nonneg θ)
    have h2 := mul_le_mul_of_nonneg_left d2 h0
    have e : ex θ (k+2) - ex θ (k+1) = 6/5*(r2 - m) - 3/5*(θ*((k+2)*r2 - (k+1)*m)) +
        θ^2 * (sg (k+2) - sg (k+1)) := by
      unfold ex; rw [en2, en1]; ring
    rw [e]
    linear_combination (6/5 : ℝ)*d1 + (3/5 : ℝ)*h2 + h1 + (1/4 : ℝ)*hθ2 - (9/10 : ℝ)*htu
  have X2 : ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2 ≤ (1211/1000 - 173*u/100)*t := by
    have h1 := mul_le_mul_of_nonneg_left (sg_diff2 k) (sq_nonneg θ)
    have h2 := mul_le_mul_of_nonneg_left d4 h0
    have h3 : r2 - r0 ≤ 2/(1983/1000 * m) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (r2 - r0) * (1983/1000 * m) ≤ (r2 - r0) * (r2 + r0) :=
        mul_le_mul_of_nonneg_left hs' (by linarith)
      linarith
    have h5 : 2/(1983/1000 * m) = 2000/1983 * t := by rw [ht]; field_simp; ring
    have h6 : θ * (1983/1000 * m) ≤ θ * (r2 + r0) := mul_le_mul_of_nonneg_left hs' h0
    have e : ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2 = 6/5*(r2 - r0) -
        3/5*(θ*((k+2)*r2 - k*r0)) + (θ^2 * (sg (k+2) - sg k) - (k:ℝ)^2*θ^2/2) := by
      unfold ex; rw [en2]; ring
    rw [e]
    have h7 : 0 ≤ u*t := mul_nonneg hu0 ht0.le
    have key : 6/5*(r2 - r0) - 3/5*(θ*((k+2)*r2 - k*r0)) ≤
        6/5*(2000/1983*t) - 9/10*(θ*(1983/1000 * m)) := by
      rw [← h5]; linarith only [h2, h3, h6]
    have e9 : θ*(1983/1000 * m) = 1983/1000 * (u*t) := by linear_combination (1983/1000 : ℝ) * htu
    rw [e9] at key
    linarith only [key, h1, h7, ht0]
  have hcore := core t u p _ _ ht0 ht1 hu0 hθ X1 X2 hp0 hp1
  have h := mul_le_mul_of_nonneg_left hcore hT.le
  have ep : (total (k+2) : ℝ) * p = 2 * total (k+1) := by rw [hp]; field_simp
  have eq : (1-p) * (total (k+2) : ℝ) = 2*((k:ℝ)+1) * total k := by
    linear_combination total_cast k - ep
  rw [mul_one, mul_add] at h
  have a1 : (total (k+2) : ℝ) * (p * sin u * exp (ex θ (k+2) - ex θ (k+1))) =
      2*(total (k+1) : ℝ) * sin u * exp (ex θ (k+2) - ex θ (k+1)) := by
    linear_combination (sin u * exp (ex θ (k+2) - ex θ (k+1))) * ep
  have a2 : (total (k+2) : ℝ) * ((1-p) * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2)) =
      2*((k:ℝ)+1) * total k * exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2) := by
    linear_combination (exp (ex θ (k+2) - ex θ k - (k:ℝ)^2*θ^2/2)) * eq
  rwa [a1, a2] at h

lemma dir_abs_le (L : ℕ) (θ : ℝ) : |dir L θ| ≤ L := by
  unfold dir
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => abs_cos_le_one _).trans ?_
  simp

lemma altM_le (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (hθ : (n:ℝ)*θ ≤ 3/2) (hθ1 : θ ≤ 1/100)
    (k : ℕ) (hk : k ≤ n) : altM θ k ≤ total k * exp (7/10 - ex θ k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hs0 : ∀ j : ℕ, j ≤ 5 → sg j = 0 := fun j hj => by
      unfold sg; rw [show j - 5 = 0 by omega]; simp
    have low : ∀ j : ℕ, j ≤ 5 → ∀ c : ℝ, √j ≤ c → ex θ j ≤ 6/5 * c := by
      intro j hj c hc
      unfold ex
      rw [hs0 j hj]
      have : 0 ≤ θ * (j * √j) := mul_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))
      linarith
    match k, ih, hk with
    | 0, _, _ =>
      have : ex θ 0 = 0 := by unfold ex; rw [hs0 0 (by norm_num)]; simp
      rw [this]; simp only [altM, total, Nat.cast_one, one_mul, sub_zero]
      exact one_le_exp (by norm_num)
    | 1, _, _ =>
      simp only [altM]; positivity
    | 2, _, _ =>
      have h2 : √((2:ℕ):ℝ) ≤ 1415/1000 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      have he := low 2 (by norm_num) _ h2
      have e : altM θ 2 = 2 := by
        simp [altM, domF, dir]
      have ht : (total 2 : ℝ) = 6 := by norm_num [total]
      rw [e, ht]
      have h3 : (-1 : ℝ) ≤ 7/10 - ex θ 2 := by linarith
      have h4 : (1/3 : ℝ) ≤ exp (-1) := by
        rw [exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (exp_pos _) (by
          have := Real.exp_one_lt_d9; linarith)
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith
    | 3, _, _ =>
      have h2 : √((3:ℕ):ℝ) ≤ 1733/1000 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      have he := low 3 (by norm_num) _ h2
      have e : altM θ 3 ≤ 4 * (2*θ) := by
        have : altM θ 3 = 2 * |sin (2*θ)| * 2 := by
          have e2 : altM θ 2 = 2 := by simp [altM, domF, dir]
          rw [altM, e2]
          norm_num [altM]
        rw [this]
        have := abs_sin_le_abs (x := 2*θ)
        rw [abs_of_nonneg (show 0 ≤ 2*θ by linarith)] at this
        linarith
      have ht : (total 3 : ℝ) = 20 := by norm_num [total]
      rw [ht]
      have h3 : (-2 : ℝ) ≤ 7/10 - ex θ 3 := by linarith
      have h4 : (1/9 : ℝ) ≤ exp (-2) := by
        rw [exp_neg, ← one_div]
        refine one_div_le_one_div_of_le (exp_pos _) ?_
        have h6 := Real.exp_one_lt_d9
        have h7 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        nlinarith only [h6, h7, exp_pos 1]
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith
    | 4, _, _ =>
      have he := low 4 (by norm_num) 2 (by
        rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)])
      have e2 : altM θ 2 = 2 := by simp [altM, domF, dir]
      have e3 : altM θ 3 ≤ 8/100 := by
        have : altM θ 3 = 2 * |sin (2*θ)| * 2 := by
          rw [altM, e2]
          norm_num [altM]
        rw [this]
        have := abs_sin_le_abs (x := 2*θ)
        rw [abs_of_nonneg (show 0 ≤ 2*θ by linarith)] at this
        linarith
      have ed : |domF 2 θ| ≤ 6 := by
        unfold domF
        have hd := dir_abs_le 3 θ
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
        have := mul_le_mul (abs_cos_le_one (((2:ℕ):ℝ)*θ)) hd (abs_nonneg _) zero_le_one
        norm_num at this ⊢
        linarith
      have e4 : altM θ 4 ≤ 13 := by
        have e : altM θ 4 = 2 * |sin (3*θ)| * altM θ 3 + |domF 2 θ| * altM θ 2 := by
          rw [show (4:ℕ) = 2+2 from rfl, altM]; norm_num
        have h1 := mul_le_mul (abs_sin_le_one (3*θ)) e3 (altM_nonneg θ 3).1 zero_le_one
        rw [e, e2]
        linarith only [h1, ed]
      have ht : (total 4 : ℝ) = 76 := by norm_num [total]
      rw [ht]
      have h3 : (-(17/10) : ℝ) ≤ 7/10 - ex θ 4 := by linarith only [he]
      have h4 : (18/100 : ℝ) ≤ exp (-(17/10)) := by
        rw [exp_neg, show (18/100:ℝ) = (100/18)⁻¹ by norm_num]
        refine inv_anti₀ (exp_pos _) ?_
        have h6 := Real.exp_one_lt_d9
        have h7 : exp (7/10) ≤ 2022/1000 := by
          refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
          unfold expU
          rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10)]; norm_num
        rw [show (17/10:ℝ) = 1 + 7/10 by norm_num, exp_add]
        have := mul_le_mul h6.le h7 (exp_pos _).le (by norm_num)
        linarith only [this]
      have h5 := le_trans h4 (exp_le_exp.mpr h3)
      linarith only [h5, e4]
    | j+5, ih, hk =>
      have h1 := ih (j+3) (by omega) (by omega)
      have h2 := ih (j+4) (by omega) (by omega)
      have hjn : ((j:ℝ)+3+1)*θ ≤ 3/2 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ h0) hθ
        have : ((j+5 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
        push_cast at this; linarith
      have hstep := step_alt θ (j+3) (by omega) h0 (by push_cast; linarith)
      rw [show j+3+2 = j+5 from rfl, show j+3+1 = j+4 from rfl,
        show ((j+3 : ℕ):ℝ) = j+3 by push_cast; ring] at hstep
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have hang : 0 ≤ ((j:ℝ)+3+1)*θ := mul_nonneg (by linarith) h0
      have hsin : 0 ≤ sin (((j:ℝ)+3+1)*θ) :=
        sin_nonneg_of_nonneg_of_le_pi hang (by linarith [pi_gt_three])
      have hy : |((j:ℝ)+3)*θ| ≤ π/2 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) h0)]
        have := pi_gt_three
        linarith [mul_le_mul_of_nonneg_right (show (j:ℝ)+3 ≤ j+3+1 by linarith) h0]
      have hdom : |domF (j+3) θ| ≤ 2*((j:ℝ)+3+1) * exp (-((j:ℝ)+3)^2*θ^2/2) := by
        unfold domF
        have hc : |cos (((j+3 : ℕ):ℝ)*θ)| ≤ exp (-((j:ℝ)+3)^2*θ^2/2) := by
          rw [show ((j+3 : ℕ):ℝ) = j+3 by push_cast; ring]
          have h3 := abs_le.mp hy
          rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨h3.1, h3.2⟩)]
          have h4 := cos_le_exp_half_sq (((j:ℝ)+3)*θ) (mul_nonneg (by linarith) h0)
            (le_trans (le_abs_self _) hy)
          refine h4.trans (le_of_eq ?_)
          congr 1; ring
        have hd := dir_abs_le (j+3+1) θ
        rw [show ((j+3+1 : ℕ):ℝ) = j+3+1 by push_cast; ring] at hd
        rw [abs_mul, abs_mul, Nat.abs_ofNat]
        have := mul_le_mul hc hd (abs_nonneg _) (exp_pos _).le
        nlinarith only [this]
      have e : altM θ (j+5) = 2 * |sin (((j:ℝ)+3+1)*θ)| * altM θ (j+4) +
          |domF (j+3) θ| * altM θ (j+3) := by
        rw [show j+5 = (j+3)+2 from rfl, altM]
        push_cast; rfl
      rw [e, abs_of_nonneg hsin]
      set C := exp (7/10 - ex θ (j+5)) with hC
      have c1 : exp (7/10 - ex θ (j+4)) = C * exp (ex θ (j+5) - ex θ (j+4)) := by
        rw [hC, ← exp_add]; ring_nf
      have c2 : exp (-((j:ℝ)+3)^2*θ^2/2) * exp (7/10 - ex θ (j+3)) =
          C * exp (ex θ (j+5) - ex θ (j+3) - ((j:ℝ)+3)^2*θ^2/2) := by
        rw [hC, ← exp_add, ← exp_add]; ring_nf
      have t1 : 2 * sin (((j:ℝ)+3+1)*θ) * altM θ (j+4) ≤
          C * (2*(total (j+4) : ℝ) * sin (((j:ℝ)+3+1)*θ) * exp (ex θ (j+5) - ex θ (j+4))) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * sin (((j:ℝ)+3+1)*θ) by linarith)
        rw [c1] at this
        refine this.trans (le_of_eq ?_)
        ring
      have t2 : |domF (j+3) θ| * altM θ (j+3) ≤ C * (2*((j:ℝ)+3+1) * total (j+3) *
          exp (ex θ (j+5) - ex θ (j+3) - ((j:ℝ)+3)^2*θ^2/2)) := by
        have := mul_le_mul hdom h1 (altM_nonneg θ (j+3)).1 (by positivity)
        refine this.trans (le_of_eq ?_)
        linear_combination (2*((j:ℝ)+3+1) * total (j+3)) * c2
      have := mul_le_mul_of_nonneg_left hstep (exp_pos (7/10 - ex θ (j+5))).le
      rw [← hC] at this
      linarith only [this, t1, t2]

/-! ### Both majorants away from zero -/

/-- Common majorant: every singleton factor is replaced by its largest value. -/
noncomputable def uM (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => 2 * uM θ (n+1) + |domF n θ| * uM θ n

lemma uM_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ uM θ n ∧ 0 ≤ uM θ (n+1) := by
  induction n with
  | zero => simp [uM]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := ih.1; have := ih.2
    rw [uM]; positivity

lemma major_le_uM (θ : ℝ) (n : ℕ) : altM θ n ≤ uM θ n ∧ allM θ n ≤ uM θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [altM, allM, uM]
    | 1, _ => simp [altM, allM, uM]
    | n+2, ih =>
      obtain ⟨a0, b0⟩ := ih n (by omega)
      obtain ⟨a1, b1⟩ := ih (n+1) (by omega)
      rw [altM, allM, uM]
      have hu := (uM_nonneg θ n).2
      constructor
      · refine add_le_add (mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
          a1 (altM_nonneg _ _).2 (by norm_num)) (mul_le_mul_of_nonneg_left a0 (abs_nonneg _))
      · refine add_le_add (mul_le_mul (mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _))
          b1 (allM_nonneg _ _).2 (by norm_num)) (mul_le_mul_of_nonneg_left b0 (abs_nonneg _))

lemma dir_sin (L : ℕ) (θ : ℝ) : dir L θ * sin θ = sin (L*θ) := by
  have h : ∀ j : ℕ, 2 * (cos (((L:ℝ) - 1 - 2*j) * θ) * sin θ) =
      sin (((L:ℝ) - 2*j)*θ) - sin (((L:ℝ) - 2*(j+1 : ℕ))*θ) := by
    intro j
    rw [sin_sub_sin]
    push_cast
    have e1 : (((L:ℝ) - 2*j)*θ - ((L:ℝ) - 2*(j+1))*θ)/2 = θ := by ring
    have e2 : (((L:ℝ) - 2*j)*θ + ((L:ℝ) - 2*(j+1))*θ)/2 = ((L:ℝ) - 1 - 2*j)*θ := by ring
    rw [e1, e2]; ring
  have h2 : 2 * (dir L θ * sin θ) = 2 * sin (L*θ) := by
    unfold dir
    rw [sum_mul, mul_sum]
    simp only [h]
    rw [sum_range_sub' (fun j : ℕ => sin (((L:ℝ) - 2*j)*θ))]
    have : ((L:ℝ) - 2*L)*θ = -(L*θ) := by ring
    rw [this, sin_neg]
    simp [two_mul]
  linarith

/-- The transposition factor away from zero. -/
lemma domF_le (k : ℕ) (θ s : ℝ) (hs : 0 < s) (h : s ≤ sin θ) : |domF k θ| ≤ 1/s + 1 := by
  have hsin : 0 < sin θ := lt_of_lt_of_le hs h
  have e : domF k θ * sin θ = sin ((2*(k:ℝ)+1)*θ) + sin θ := by
    have h1 := dir_sin (k+1) θ
    have : domF k θ * sin θ = 2 * cos (k*θ) * sin (((k+1 : ℕ):ℝ)*θ) := by
      unfold domF; rw [← h1]; ring
    rw [this]
    have h2 : sin ((2*(k:ℝ)+1)*θ) + sin θ =
        2 * sin (((k+1 : ℕ):ℝ)*θ) * cos (k*θ) := by
      rw [sin_add_sin]
      congr 2
      · congr 1; push_cast; ring
      · ring
    rw [h2]; ring
  have h3 : |domF k θ| * sin θ ≤ 1 + sin θ := by
    rw [← abs_of_pos hsin, ← abs_mul, e, abs_of_pos hsin]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hsin]
    linarith [abs_sin_le_one ((2*(k:ℝ)+1)*θ)]
  have h4 : |domF k θ| ≤ 1/sin θ + 1 := by
    rw [show 1/sin θ + 1 = (1 + sin θ)/sin θ by field_simp, le_div_iff₀ hsin]
    exact h3
  exact h4.trans (by
    have := one_div_le_one_div_of_le hs h
    linarith)

/-- `uM θ k ≤ total k * exp (-G k)` when, at every step to rank `k+2 ≤ n`, either the
exponent `G` does not grow, or its growth `h` and the size `ρ` of the transposition factor
satisfy the displayed one-step inequality. -/
lemma uM_le (θ : ℝ) (n : ℕ) (G : ℕ → ℝ) (G0 : G 0 = 0) (G1 : G 1 = 0)
    (hstep : ∀ k, k+2 ≤ n → ∃ h ρ : ℝ, 0 ≤ h ∧ G (k+2) - G (k+1) ≤ h ∧ G (k+2) - G k ≤ 2*h ∧
      |domF k θ| ≤ 2*((k:ℝ)+1) * ρ ∧
      ((h = 0 ∧ ρ = 1) ∨
        (40 ≤ k+1 ∧ 0 ≤ ρ ∧ ρ * exp h ≤ 1 ∧ 1/5 * exp h + 4/5 * ρ * exp (2*h) ≤ 1)))
    (k : ℕ) (hk : k ≤ n) : uM θ k ≤ total k * exp (-(G k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih, hk with
    | 0, _, _ => simp [uM, total, G0]
    | 1, _, _ => simp [uM, total, G1]
    | j+2, ih, hk =>
      have h0 := ih j (by omega) (by omega)
      have h1 := ih (j+1) (by omega) (by omega)
      have hT0 := total_pos j
      have hT1 := total_pos (j+1)
      obtain ⟨h, ρ, hh, g1, g0, hd, hcase⟩ := hstep j hk
      have hρ : 0 ≤ ρ := by
        rcases hcase with ⟨_, hρ⟩ | ⟨_, hρ, _⟩
        · rw [hρ]; norm_num
        · exact hρ
      set C := exp (-(G (j+2))) with hC
      set e := exp h with he
      have he0 : 0 < e := exp_pos _
      have hf0 : exp (2*h) = e * e := by rw [he, ← exp_add]; ring_nf
      have c1 : exp (-(G (j+1))) ≤ C * e := by
        rw [hC, he, ← exp_add, exp_le_exp]; linarith
      have c0 : exp (-(G j)) ≤ C * (e*e) := by
        rw [hC, ← hf0, ← exp_add, exp_le_exp]; linarith
      have h1' : uM θ (j+1) ≤ total (j+1) * (C * e) :=
        h1.trans (mul_le_mul_of_nonneg_left c1 hT1.le)
      have h0' : uM θ j ≤ total j * (C * (e*e)) :=
        h0.trans (mul_le_mul_of_nonneg_left c0 hT0.le)
      have hB : 2*((j:ℝ)+1) * total j = total (j+2) - 2 * total (j+1) := by
        rw [total_cast]; ring
      set A : ℝ := 2 * (total (j+1) : ℝ) with hA
      set T : ℝ := (total (j+2) : ℝ) with hT
      have hsum : A * e + (T - A) * (ρ * (e*e)) ≤ T := by
        have hT0' : 0 ≤ T := by rw [hT]; positivity
        rcases hcase with ⟨h00, hρ1⟩ | ⟨hj, _, hρ1, hmain⟩
        · have : e = 1 := by rw [he, h00, exp_zero]
          rw [this, hρ1]; linarith
        · have hp : A ≤ 1/5 * T := by
            have lo := (ratio_bounds (j+1)).1
            rw [show j+1+1 = j+2 from rfl] at lo
            have h9 : (8:ℝ) ≤ √(2*(((j+1 : ℕ)):ℝ)+1) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              have : (40:ℝ) ≤ ((j+1 : ℕ):ℝ) := by exact_mod_cast hj
              linarith
            have h10 : (9:ℝ) ≤ √(2*(((j+1 : ℕ)):ℝ)+1) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]
              have : (40:ℝ) ≤ ((j+1 : ℕ):ℝ) := by exact_mod_cast hj
              linarith
            have := mul_le_mul_of_nonneg_right
              (show (10:ℝ) ≤ 1 + √(2*(((j+1 : ℕ)):ℝ)+1) by linarith) hT1.le
            rw [hA, hT]
            linarith
          have h2 : ρ * (e*e) ≤ e := by
            rw [← mul_assoc]; exact mul_le_of_le_one_left he0.le hρ1
          have h3 := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h2)
          rw [hf0] at hmain
          have h4 := mul_le_mul_of_nonneg_left hmain hT0'
          linear_combination h3 + h4
      have t1 : 2 * uM θ (j+1) ≤ C * (A * e) := by
        have := mul_le_mul_of_nonneg_left h1' (show (0:ℝ) ≤ 2 by norm_num)
        refine this.trans (le_of_eq ?_)
        rw [hA]; ring
      have t2 : |domF j θ| * uM θ j ≤ C * ((T - A) * (ρ * (e*e))) := by
        have := mul_le_mul hd h0' (uM_nonneg θ j).1 (by positivity)
        refine this.trans (le_of_eq ?_)
        rw [← hB]; ring
      have := mul_le_mul_of_nonneg_left hsum (exp_pos (-(G (j+2)))).le
      rw [← hC, mul_add] at this
      rw [uM]
      linarith only [this, t1, t2]

/-! ### The integrals -/

/-- `x^m e^(-cx)` decreases from `x₀` on when `m ≤ c x₀`. -/
lemma pow_exp_le (x0 x c : ℝ) (m : ℕ) (h0 : 0 < x0) (h : x0 ≤ x) (hm : (m:ℝ) ≤ c * x0) :
    x^m * exp (-(c*x)) ≤ x0^m * exp (-(c*x0)) := by
  have hc : 0 ≤ c := by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left (this.trans hm) h0
  have h1 : x ≤ x0 * exp ((x - x0)/x0) := by
    have := add_one_le_exp ((x - x0)/x0)
    have h2 := mul_le_mul_of_nonneg_left this h0.le
    have e : x0 * ((x - x0)/x0 + 1) = x := by field_simp; ring
    linarith
  have h3 : x^m ≤ x0^m * exp (c*(x - x0)) := by
    refine (pow_le_pow_left₀ (le_trans h0.le h) h1 m).trans ?_
    rw [mul_pow, ← exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg h0.le _)
    rw [mul_div_assoc', div_le_iff₀ h0]
    have := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)
    linear_combination this
  refine (mul_le_mul_of_nonneg_right h3 (exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← exp_add]
  ring_nf

lemma exp_neg_le (x b : ℝ) (hb : 0 < b) (h : b ≤ exp x) : exp (-x) ≤ 1/b := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hb h

lemma integral_gauss (S a : ℝ) (hS : 0 < S) :
    ∫ θ in (0:ℝ)..a, θ * exp (-(S*θ^2/2)) ≤ 1/S := by
  have h : ∫ θ in (0:ℝ)..a, θ * exp (-(S*θ^2/2)) =
      (-exp (-(S*a^2/2))/S) - (-exp (-(S*0^2/2))/S) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun θ => -exp (-(S*θ^2/2))/S) (fun θ _ => ?_)
      ((by fun_prop : Continuous fun θ => θ * exp (-(S*θ^2/2))).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun θ : ℝ => -(S*θ^2/2)) (-(S*θ)) θ := by
      have := (((hasDerivAt_pow 2 θ).const_mul S).div_const 2).neg
      refine this.congr_deriv ?_
      push_cast; ring
    have h2 := (h1.exp.neg).div_const S
    refine h2.congr_deriv ?_
    field_simp
  rw [h]
  have e : exp (-(S*0^2/2)) = 1 := by simp
  rw [e]
  have : 0 ≤ exp (-(S*a^2/2))/S := by positivity
  have e2 : -exp (-(S*a^2/2))/S - -1/S = 1/S - exp (-(S*a^2/2))/S := by ring
  rw [e2]; linarith

lemma integral_tail (f : ℝ → ℝ) (hf : Continuous f) (a b C : ℝ) (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ C * θ) (hC : 0 ≤ C) :
    ∫ θ in a..b, f θ ≤ C * (b^2/2) := by
  have h1 : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, C * θ :=
    integral_mono_on hab (hf.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) h
  rw [intervalIntegral.integral_const_mul, integral_id] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have := sq_nonneg a
  linarith

lemma sin_low (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/40) : 999/1000 * θ ≤ sin θ := by
  have h := Real.sin_ge_sub_cube h0
  have h2 : θ^2 ≤ (1/40)^2 := pow_le_pow_left₀ h0 h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  rw [show θ^3 = θ*θ^2 by ring] at h
  linarith only [h, h3, h0]

set_option maxHeartbeats 1000000 in
/-- The analytic estimate of `ErrorBound` holds from rank 161 on. -/
theorem errorBound (n : ℕ) (hn : 161 ≤ n) : ErrorBound n := by
  unfold ErrorBound
  have hnr : (161:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hT := total_pos n
  set a : ℝ := 3/(2*n) with ha
  set b : ℝ := 4/n with hb
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [ha, hb, div_le_div_iff₀ (by positivity) hn0]; linarith
  have hbv : b ≤ 1/40 := by
    rw [hb, div_le_iff₀ hn0]; linarith
  have hbπ : b ≤ π/2 := by linarith [pi_gt_three]
  have haπ : π/(2*n) ≥ a := by
    rw [ha]
    exact div_le_div_of_nonneg_right (by linarith [pi_gt_three]) (by positivity)
  have haπ2 : π/(2*n) ≤ π/2 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have hcA := continuous_altM n
  have hcM := continuous_allM n
  have hcU : Continuous (fun θ => uM θ n) := by
    have : ∀ k, Continuous (fun θ => uM θ k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        match k, ih with
        | 0, _ => simp [uM, continuous_const]
        | 1, _ => simp [uM, continuous_const]
        | k+2, ih =>
          have h0 := ih k (by omega)
          have h1 := ih (k+1) (by omega)
          have := continuous_domF k
          simp only [uM]
          fun_prop
    exact this n
  set f : ℝ → ℝ := fun θ => sin θ * altM θ n with hf
  set g : ℝ → ℝ := fun θ => sin θ * uM θ n with hg
  have hcf : Continuous f := by rw [hf]; fun_prop
  have hcg : Continuous g := by rw [hg]; fun_prop
  have hfi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hcf.intervalIntegrable u v
  have hgi : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v :=
    fun u v => hcg.intervalIntegrable u v
  have hsin : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π/2 → 0 ≤ sin θ := fun θ h0 h1 =>
    sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hfg : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π/2 → f θ ≤ g θ := fun θ h0 h1 =>
    mul_le_mul_of_nonneg_left (major_le_uM θ n).1 (hsin θ h0 h1)
  -- split the two integrals
  have hA : ∫ θ in (0:ℝ)..(π/2), f θ ≤ (∫ θ in (0:ℝ)..a, f θ) + (∫ θ in a..b, g θ) +
      ∫ θ in b..(π/2), g θ := by
    rw [← integral_add_adjacent_intervals (hfi 0 b) (hfi b (π/2)),
      ← integral_add_adjacent_intervals (hfi 0 a) (hfi a b)]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact integral_mono_on hab (hfi _ _) (hgi _ _) fun θ hθ =>
        hfg θ (ha0.le.trans hθ.1) (hθ.2.trans hbπ)
    · exact integral_mono_on hbπ (hfi _ _) (hgi _ _) fun θ hθ =>
        hfg θ ((ha0.le.trans hab).trans hθ.1) hθ.2
  have hB : ∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n ≤
      (∫ θ in a..b, g θ) + ∫ θ in b..(π/2), g θ := by
    rw [integral_add_adjacent_intervals (hgi _ _) (hgi _ _)]
    have h1 : ∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n ≤ ∫ θ in (π/(2*n))..(π/2), g θ := by
      refine integral_mono_on haπ2 ((by fun_prop : Continuous fun θ => sin θ * allM θ n)
        |>.intervalIntegrable _ _) (hgi _ _) fun θ hθ => ?_
      exact mul_le_mul_of_nonneg_left (major_le_uM θ n).2
        (hsin θ ((ha0.le.trans haπ).trans hθ.1) hθ.2)
    refine h1.trans (integral_mono_interval haπ haπ2 le_rfl ?_ (hgi _ _))
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun θ hθ => ?_)
    exact mul_nonneg (hsin θ (le_of_lt (lt_trans ha0 hθ.1)) hθ.2) (uM_nonneg θ n).1
  -- the piece near zero
  set s : ℝ := √n with hs
  have hs2 : s^2 = n := sq_sqrt hn0.le
  have hs1 : (1268/100 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hn0.le]; linarith
  set S : ℝ := sg n with hS
  have hSlow : 3/40 * (n:ℝ)^3 ≤ S := by
    rw [hS]; unfold sg
    have e : (((n-5 : ℕ)):ℝ) = n - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e]
    have h1 : 156/161 * (n:ℝ) ≤ n - 5 := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    rw [mul_pow] at h2
    have h3 : (0:ℝ) ≤ n^3 := by positivity
    linarith only [h2, h3]
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hSlow
  have T1 : ∫ θ in (0:ℝ)..a, f θ ≤
      total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) := by
    set C : ℝ := total n * exp (31/10 - 6/5*s) with hC
    have h1 : ∫ θ in (0:ℝ)..a, f θ ≤ ∫ θ in (0:ℝ)..a, C * (θ * exp (-(S*θ^2/2))) := by
      refine integral_mono_on ha0.le (hfi _ _) ((by fun_prop : Continuous fun θ =>
        C * (θ * exp (-(S*θ^2/2)))).intervalIntegrable _ _) fun θ hθ => ?_
      obtain ⟨h0, h1⟩ := hθ
      have hnθ : (n:ℝ)*θ ≤ 3/2 := by
        have := mul_le_mul_of_nonneg_left h1 hn0.le
        have e : (n:ℝ)*a = 3/2 := by rw [ha]; field_simp
        linarith
      have h100 : θ ≤ 1/100 := by
        refine h1.trans ?_
        rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hM := altM_le n θ h0 hnθ h100 n le_rfl
      have hex : 7/10 - ex θ n ≤ 31/10 - 6/5*s + -(S*θ^2/2) := by
        have e : ex θ n = 6/5*(s - θ*(n*s)/2) + θ^2 * S := rfl
        rw [e]
        have h2 : (3/5 : ℝ)*(θ*(n*s)) ≤ 12/5 + S*θ^2/2 := by
          have h3 := sq_nonneg (S*θ - 3/5*(n*s))
          have h4 : (3/5*((n:ℝ)*s))^2 ≤ 2*S*(12/5) := by
            have e4 : (3/5*((n:ℝ)*s))^2 = 9/25 * (n:ℝ)^3 := by
              rw [mul_pow, mul_pow, hs2]; ring
            rw [e4]; linarith
          have h5 : S * ((3/5 : ℝ)*(θ*(n*s))) ≤ S * (12/5 + S*θ^2/2) := by
            linear_combination (1/2 : ℝ) * h3 + (1/2 : ℝ) * h4
          exact le_of_mul_le_mul_left h5 hS0
        linarith
      have h6 := hM.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hT.le)
      rw [exp_add, ← mul_assoc, ← hC] at h6
      have hsθ : sin θ ≤ θ := sin_le h0
      have h7 := mul_le_mul hsθ h6 (altM_nonneg θ n).1 h0
      refine le_trans h7 (le_of_eq ?_)
      ring
    rw [intervalIntegral.integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (integral_gauss S a hS0).trans ?_
    rw [div_le_div_iff₀ hS0 (by positivity)]
    linarith
  -- the two pieces away from zero
  have T2 : ∫ θ in a..b, g θ ≤ total n * exp (1/4 - 13*n/120) * (b^2/2) := by
    refine integral_tail g hcg a b _ hab (fun θ hθ => ?_) (by positivity)
    obtain ⟨h0, h1⟩ := hθ
    have hθ0 : 0 ≤ θ := ha0.le.trans h0
    have hθπ : θ ≤ π/2 := h1.trans hbπ
    have hsa : 999/1000 * a ≤ sin θ := by
      refine (sin_low a ha0.le (hab.trans hbv)).trans ?_
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθπ h0
    have hsa0 : (0:ℝ) < 999/1000 * a := by positivity
    have hinv : 1/(999/1000 * a) ≤ 668/1000 * n := by
      rw [div_le_iff₀ hsa0, ha]
      have e : 668/1000 * (n:ℝ) * (999/1000 * (3/(2*n))) = 668/1000*999/1000*3/2 := by
        field_simp
      rw [e]; norm_num
    have hdom : ∀ (ρ : ℝ) (K : ℕ), (∀ k : ℕ, K ≤ k+1 → k+2 ≤ n →
        668/1000 * (n:ℝ) + 1 ≤ 2*((k:ℝ)+1) * ρ) →
        ∀ k, K ≤ k+1 → k+2 ≤ n → |domF k θ| ≤ 2*((k:ℝ)+1) * ρ := by
      intro ρ K hyp k h1 h2
      have := domF_le k θ _ hsa0 hsa
      exact this.trans (le_trans (by linarith) (hyp k h1 h2))
    have eb : ∀ x : ℝ, |x| ≤ 1 → exp x ≤ 1 + x + x^2/2 + |x|^3 * (2/9) :=
      fun x hx => exp_le_expU x hx
    have e1 : exp (3/20 : ℝ) ≤ 1162/1000 := by
      refine (eb _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/20)]; norm_num
    have e2 : exp (1/4 : ℝ) ≤ 1285/1000 := by
      refine (eb _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
    have dbl : ∀ x : ℝ, exp (2*x) = exp x * exp x := fun x => by rw [← exp_add, two_mul]
    have d1 := hdom (7/10) (n/2+1) (fun k h1 h2 => by
      have : (n:ℝ) ≤ 2*k+1 := by exact_mod_cast (by omega : n ≤ 2*k+1)
      linarith)
    have d2 := hdom (53/100) (2*n/3+1) (fun k h1 h2 => by
      have : 2*(n:ℝ) ≤ 3*k+2 := by exact_mod_cast (by omega : 2*n ≤ 3*k+2)
      linarith)
    set G : ℕ → ℝ := fun k => 3/20 * (((k - (n/2+1) : ℕ)) : ℝ) +
      1/10 * (((k - (2*n/3+1) : ℕ)) : ℝ) with hG
    have step : ∀ (K j : ℕ), K ≤ j+1 →
        (((j+2 - K : ℕ)) : ℝ) - ((j+1 - K : ℕ) : ℝ) ≤ 1 ∧
        (((j+2 - K : ℕ)) : ℝ) - ((j - K : ℕ) : ℝ) ≤ 2 := by
      intro K j _
      have h1 : j+2-K ≤ (j+1-K) + 1 := by omega
      have h2 : j+2-K ≤ (j-K) + 2 := by omega
      have h1' : (((j+2 - K : ℕ)) : ℝ) ≤ ((j+1 - K : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have h2' : (((j+2 - K : ℕ)) : ℝ) ≤ ((j - K : ℕ) : ℝ) + 2 := by exact_mod_cast h2
      constructor <;> linarith
    have zero : ∀ (K j : ℕ), j+2 ≤ K →
        (((j+2 - K : ℕ)) : ℝ) = 0 ∧ (((j+1 - K : ℕ)) : ℝ) = 0 ∧ (((j - K : ℕ)) : ℝ) = 0 := by
      intro K j h
      rw [show j+2-K = 0 by omega, show j+1-K = 0 by omega, show j-K = 0 by omega]
      simp
    have U := uM_le θ n G
      (by simp only [hG]; rw [show 0 - (n/2+1) = 0 by omega, show 0 - (2*n/3+1) = 0 by omega]; simp)
      (by simp only [hG]; rw [show 1 - (n/2+1) = 0 by omega, show 1 - (2*n/3+1) = 0 by omega]; simp)
      (fun j hj => by
        rcases le_or_gt (j+2) (n/2+1) with c1 | c1
        · obtain ⟨z1, z2, z3⟩ := zero _ _ c1
          obtain ⟨y1, y2, y3⟩ := zero (2*n/3+1) j (by omega)
          refine ⟨0, 1, le_rfl, ?_, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
          · simp only [hG, z1, z2, y1, y2]; norm_num
          · simp only [hG, z1, z3, y1, y3]; norm_num
          · unfold domF
            have hd := dir_abs_le (j+1) θ
            rw [show ((j+1 : ℕ):ℝ) = j+1 by push_cast; ring] at hd
            rw [abs_mul, abs_mul, Nat.abs_ofNat]
            have := mul_le_mul (abs_cos_le_one ((j:ℝ)*θ)) hd (abs_nonneg _) zero_le_one
            linarith
        obtain ⟨s1, s2⟩ := step (n/2+1) j (by omega)
        rcases le_or_gt (j+2) (2*n/3+1) with c2 | c2
        · obtain ⟨y1, y2, y3⟩ := zero _ _ c2
          refine ⟨3/20, 7/10, by norm_num, ?_, ?_, d1 j (by omega) hj,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · simp only [hG, y1, y2]; linarith
          · simp only [hG, y1, y3]; linarith
          · rw [dbl]
            have := mul_le_mul e1 e1 (exp_pos _).le (by norm_num)
            linarith
        · obtain ⟨u1, u2⟩ := step (2*n/3+1) j (by omega)
          refine ⟨1/4, 53/100, by norm_num, ?_, ?_, d2 j (by omega) hj,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · simp only [hG]; linarith
          · simp only [hG]; linarith
          · rw [dbl]
            have := mul_le_mul e2 e2 (exp_pos _).le (by norm_num)
            linarith)
      n le_rfl
    have hU : uM θ n ≤ total n * exp (1/4 - 13*n/120) := by
      have g1 : (n:ℝ) - 2 ≤ 2 * (((n - (n/2+1) : ℕ)) : ℝ) := by
        have : n ≤ 2*(n - (n/2+1)) + 2 := by omega
        have : (n:ℝ) ≤ 2 * (((n - (n/2+1) : ℕ)) : ℝ) + 2 := by exact_mod_cast this
        linarith
      have g2 : (n:ℝ) - 3 ≤ 3 * (((n - (2*n/3+1) : ℕ)) : ℝ) := by
        have : n ≤ 3*(n - (2*n/3+1)) + 3 := by omega
        have : (n:ℝ) ≤ 3 * (((n - (2*n/3+1) : ℕ)) : ℝ) + 3 := by exact_mod_cast this
        linarith
      refine U.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hT.le)
      simp only [hG]
      linarith
    have h2 := mul_le_mul (sin_le hθ0) hU (uM_nonneg θ n).1 hθ0
    refine le_trans h2 (le_of_eq ?_)
    ring
  have T3 : ∫ θ in b..(π/2), g θ ≤ total n * exp (1/4 - 3*n/16) * ((π/2)^2/2) := by
    refine integral_tail g hcg b (π/2) _ hbπ (fun θ hθ => ?_) (by positivity)
    obtain ⟨h0, h1⟩ := hθ
    have hθ0 : 0 ≤ θ := (ha0.le.trans hab).trans h0
    have hb0 : 0 < b := by positivity
    have hsb : 999/1000 * b ≤ sin θ := by
      refine (sin_low b hb0.le hbv).trans ?_
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 h0
    have hsb0 : (0:ℝ) < 999/1000 * b := by positivity
    have hinv : 1/(999/1000 * b) ≤ 2503/10000 * n := by
      rw [div_le_iff₀ hsb0, hb]
      have e : 2503/10000 * (n:ℝ) * (999/1000 * (4/n)) = 2503/10000*999/1000*4 := by
        field_simp
      rw [e]; norm_num
    have e2 : exp (1/4 : ℝ) ≤ 1285/1000 := by
      refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
      unfold expU
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
    have U := uM_le θ n (fun k => 1/4 * (((k - (n/4+1) : ℕ)) : ℝ))
      (by rw [show 0 - (n/4+1) = 0 by omega]; simp)
      (by rw [show 1 - (n/4+1) = 0 by omega]; simp)
      (fun j hj => by
        rcases le_or_gt (j+2) (n/4+1) with c | c
        · rw [show j+2 - (n/4+1) = 0 by omega, show j+1 - (n/4+1) = 0 by omega,
            show j - (n/4+1) = 0 by omega]
          refine ⟨0, 1, le_rfl, by simp, by simp, ?_, Or.inl ⟨rfl, rfl⟩⟩
          unfold domF
          have hd := dir_abs_le (j+1) θ
          rw [show ((j+1 : ℕ):ℝ) = j+1 by push_cast; ring] at hd
          rw [abs_mul, abs_mul, Nat.abs_ofNat]
          have := mul_le_mul (abs_cos_le_one ((j:ℝ)*θ)) hd (abs_nonneg _) zero_le_one
          linarith
        · have h1 : j+2-(n/4+1) ≤ (j+1-(n/4+1)) + 1 := by omega
          have h2 : j+2-(n/4+1) ≤ (j-(n/4+1)) + 2 := by omega
          have h1' : (((j+2 - (n/4+1) : ℕ)) : ℝ) ≤ ((j+1 - (n/4+1) : ℕ) : ℝ) + 1 := by
            exact_mod_cast h1
          have h2' : (((j+2 - (n/4+1) : ℕ)) : ℝ) ≤ ((j - (n/4+1) : ℕ) : ℝ) + 2 := by
            exact_mod_cast h2
          refine ⟨1/4, 53/100, by norm_num, by linarith, by linarith, ?_,
            Or.inr ⟨by omega, by norm_num, by linarith, ?_⟩⟩
          · have := domF_le j θ _ hsb0 hsb
            refine this.trans (le_trans (add_le_add hinv le_rfl) ?_)
            have : (n:ℝ) ≤ 4*j+3 := by exact_mod_cast (by omega : n ≤ 4*j+3)
            linarith
          · rw [show (2:ℝ)*(1/4) = 1/4 + 1/4 by norm_num, exp_add]
            have := mul_le_mul e2 e2 (exp_pos _).le (by norm_num)
            linarith)
      n le_rfl
    have hU : uM θ n ≤ total n * exp (1/4 - 3*n/16) := by
      refine U.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hT.le)
      have : 3*n ≤ 4*(n - (n/4+1)) + 4 := by omega
      have : 3*(n:ℝ) ≤ 4 * (((n - (n/4+1) : ℕ)) : ℝ) + 4 := by exact_mod_cast this
      linarith
    have h2 := mul_le_mul (sin_le hθ0) hU (uM_nonneg θ n).1 hθ0
    refine le_trans h2 (le_of_eq ?_)
    ring
  -- assembly
  have tot : (∫ θ in (0:ℝ)..(π/2), f θ) + (∫ θ in (π/(2*n))..(π/2), sin θ * allM θ n) ≤
      total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) +
      2 * (total n * exp (1/4 - 13*n/120) * (b^2/2)) +
      2 * (total n * exp (1/4 - 3*n/16) * ((π/2)^2/2)) := by
    linarith only [hA, hB, T1, T2, T3]
  refine lt_of_le_of_lt tot ?_
  have e14 : exp (1/4 : ℝ) ≤ 1285/1000 := by
    refine (exp_le_expU _ (by rw [abs_of_nonneg] <;> norm_num)).trans ?_
    unfold expU
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]; norm_num
  have e1 : (27182818/10000000 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have epow : ∀ k : ℕ, (27182818/10000000 : ℝ)^k ≤ exp k := by
    intro k
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) e1 k
  -- the piece near zero
  have PA : s^3 * exp (31/10 - 6/5*s) ≤ 2040/181000 := by
    have h1 := pow_exp_le (1268/100) s (6/5) 3 (by norm_num) hs1 (by norm_num)
    have h2 : exp (31/10 - 6/5*s) = exp (31/10) * exp (-(6/5*s)) := by
      rw [← exp_add]; ring_nf
    have h3 : exp (31/10 : ℝ) * exp (-(6/5*(1268/100))) = exp (-(12116/1000)) := by
      rw [← exp_add]; norm_num
    have h4 : (181000 : ℝ) ≤ exp (12116/1000) := by
      rw [show (12116/1000 : ℝ) = ((12:ℕ):ℝ) + 116/1000 by norm_num, exp_add]
      have h5 : (1116/1000 : ℝ) ≤ exp (116/1000) := by
        have := add_one_le_exp (116/1000 : ℝ); linarith
      have := mul_le_mul (epow 12) h5 (by norm_num) (exp_pos _).le
      refine le_trans ?_ this
      norm_num
    have h6 := exp_neg_le (12116/1000) 181000 (by norm_num) h4
    have h7 := mul_le_mul_of_nonneg_left h1 (exp_pos (31/10 : ℝ)).le
    calc s^3 * exp (31/10 - 6/5*s) = exp (31/10) * (s^3 * exp (-(6/5*s))) := by rw [h2]; ring
      _ ≤ exp (31/10) * ((1268/100)^3 * exp (-(6/5*(1268/100)))) := h7
      _ = (1268/100)^3 * exp (-(12116/1000)) := by rw [← h3]; ring
      _ ≤ (1268/100)^3 * (1/181000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 2040/181000 := by norm_num
  have PB : (n:ℝ)^3 * exp (-(13/120*n)) ≤ 4174000/37000000 := by
    have h1 := pow_exp_le 161 n (13/120) 3 (by norm_num) hnr (by norm_num)
    have h4 : (37000000 : ℝ) ≤ exp (13/120*161) := by
      rw [show (13/120*161 : ℝ) = ((17:ℕ):ℝ) + 53/120 by norm_num, exp_add]
      have h5 : (1538/1000 : ℝ) ≤ exp (53/120) := by
        have := quadratic_le_exp_of_nonneg (x := (53/120 : ℝ)) (by norm_num)
        refine le_trans ?_ this
        norm_num
      have := mul_le_mul (epow 17) h5 (by norm_num) (exp_pos _).le
      refine le_trans ?_ this
      norm_num
    have h6 := exp_neg_le (13/120*161) 37000000 (by norm_num) h4
    calc (n:ℝ)^3 * exp (-(13/120*n)) ≤ 161^3 * exp (-(13/120*161)) := h1
      _ ≤ 161^3 * (1/37000000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 4174000/37000000 := by norm_num
  have PC : (n:ℝ)^5 * exp (-(3/16*n)) ≤ 1/90 := by
    have h1 := pow_exp_le 161 n (3/16) 5 (by norm_num) hnr (by norm_num)
    have h4 : (10000000000000 : ℝ) ≤ exp (3/16*161) := by
      refine le_trans ?_ (exp_le_exp.mpr (show ((30:ℕ):ℝ) ≤ 3/16*161 by norm_num))
      refine le_trans ?_ (epow 30)
      norm_num
    have h6 := exp_neg_le (3/16*161) 10000000000000 (by norm_num) h4
    calc (n:ℝ)^5 * exp (-(3/16*n)) ≤ 161^5 * exp (-(3/16*161)) := h1
      _ ≤ 161^5 * (1/10000000000000) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 1/90 := by norm_num
  have hsn : s ≤ n/(1268/100) := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hs1 (sqrt_nonneg (n:ℝ))
    rw [← hs] at this
    have e : s * s = n := by rw [← sq, hs2]
    linarith only [this, e]
  have eB : exp (1/4 - 13*n/120) = exp (1/4) * exp (-(13/120*n)) := by
    rw [← exp_add]; ring_nf
  have eC : exp (1/4 - 3*n/16) = exp (1/4) * exp (-(3/16*n)) := by
    rw [← exp_add]; ring_nf
  have hs0 : 0 ≤ s := by linarith
  have QB : (n:ℝ)^2 * s * exp (1/4 - 13*n/120) ≤ 1285/1000 * (4174000/37000000) / (1268/100) := by
    have h1 : (n:ℝ)^2 * s ≤ (n:ℝ)^3 / (1268/100) := by
      have := mul_le_mul_of_nonneg_left hsn (sq_nonneg (n:ℝ))
      refine this.trans (le_of_eq ?_)
      ring
    rw [eB]
    calc (n:ℝ)^2 * s * (exp (1/4) * exp (-(13/120*n)))
        ≤ (n:ℝ)^3 / (1268/100) * (exp (1/4) * exp (-(13/120*n))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = exp (1/4) * ((n:ℝ)^3 * exp (-(13/120*n))) / (1268/100) := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul e14 PB (by positivity) (by norm_num)
  have QC : (n:ℝ)^4 * s * exp (1/4 - 3*n/16) ≤ 1285/1000 * (1/90) / (1268/100) := by
    have h1 : (n:ℝ)^4 * s ≤ (n:ℝ)^5 / (1268/100) := by
      have := mul_le_mul_of_nonneg_left hsn (pow_nonneg hn0.le 4)
      refine this.trans (le_of_eq ?_)
      ring
    rw [eC]
    calc (n:ℝ)^4 * s * (exp (1/4) * exp (-(3/16*n)))
        ≤ (n:ℝ)^5 / (1268/100) * (exp (1/4) * exp (-(3/16*n))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = exp (1/4) * ((n:ℝ)^5 * exp (-(3/16*n))) / (1268/100) := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact mul_le_mul e14 PC (by positivity) (by norm_num)
  have hπ : π^2 ≤ 10 := by
    have h1 := pi_lt_d2
    nlinarith only [h1, pi_pos]
  have QC' : π^2 * ((n:ℝ)^4 * s * exp (1/4 - 3*n/16)) ≤
      10 * (1285/1000 * (1/90) / (1268/100)) :=
    mul_le_mul hπ QC (by positivity) (by norm_num)
  have en : (n:ℝ)^4 * s * (40/(3*(n:ℝ)^3)) = 40/3 * s^3 := by
    rw [show s^3 = s^2 * s by ring, hs2]; field_simp
  have eb : (n:ℝ)^4 * s * (b^2/2) = 8 * ((n:ℝ)^2 * s) := by
    rw [hb]; field_simp; ring
  rw [lt_div_iff₀ (by positivity)]
  have e : (total n * exp (31/10 - 6/5*s) * (40/(3*(n:ℝ)^3)) +
        2 * (total n * exp (1/4 - 13*n/120) * (b^2/2)) +
        2 * (total n * exp (1/4 - 3*n/16) * ((π/2)^2/2))) * ((n:ℝ)^4 * s) =
      total n * (40/3 * (s^3 * exp (31/10 - 6/5*s)) +
        16 * ((n:ℝ)^2 * s * exp (1/4 - 13*n/120)) +
        1/4 * (π^2 * ((n:ℝ)^4 * s * exp (1/4 - 3*n/16)))) := by
    linear_combination (total n * exp (31/10 - 6/5*s)) * en +
      (2 * total n * exp (1/4 - 13*n/120)) * eb
  rw [e, mul_comm (3/4 : ℝ)]
  refine mul_lt_mul_of_pos_left ?_ hT
  linarith only [PA, QB, QC']

end DukesSignedInvolutions
