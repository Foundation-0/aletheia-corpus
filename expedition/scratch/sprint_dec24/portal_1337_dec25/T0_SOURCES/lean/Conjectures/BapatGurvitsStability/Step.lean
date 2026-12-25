import Conjectures.BapatGurvitsStability.Elimination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bapat–Gurvits stability: the elimination inequality

With the constants `cc 1 = 0`, `cc 2 = 1 / 8`, `cc n = (2 n - 1) / (96 (n - 2))` for `n ≥ 3`, the
main theorem `step` says that under the normalization of `elim_data` the logarithmic gain of one
elimination, plus `cc (n - 1)` times the variance term of the eliminated form, is at least `cc n`
times the variance term of the original form.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- The constants of the induction. -/
noncomputable def cc (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else if n = 2 then 1 / 8 else (2 * n - 1) / (96 * (n - 2))

theorem cc_one : cc 1 = 0 := by simp [cc]

theorem cc_two : cc 2 = 1 / 8 := by simp [cc]

theorem cc_add_three (k : ℕ) : cc (k + 3) = (2 * k + 5) / (96 * (k + 1)) := by
  rw [cc, ite_eq_right (by omega), ite_eq_right (by omega)]
  push_cast
  congr 1 <;> ring

theorem cc_ge {n : ℕ} (hn : 2 ≤ n) : 1 / 48 ≤ cc n := by
  obtain rfl | hn := hn.eq_or_lt
  · rw [cc_two]; norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n from hn)
    rw [cc_add_three, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

theorem log_upper_nonneg {z : ℝ} (hz : 0 ≤ z) : 3 * z ^ 2 / (6 + 4 * z) ≤ z - Real.log (1 + z) := by
  let g : ℝ → ℝ := fun z => z - Real.log (1 + z) - 3 * z ^ 2 / (6 + 4 * z)
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (1 - 1 / (1 + x) -
      (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => 6 + 4 * z) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).const_add 6
    have h3 : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (3 * (2 * x)) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).const_mul 3
    exact ((hasDerivAt_id x).fun_sub (h1.log (by positivity))).fun_sub
      (h3.fun_div h2 (by positivity))
  have hm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hd x hx'.le).deriv]
      have : 1 - 1 / (1 + x) - (3 * (2 * x) * (6 + 4 * x) - 3 * x ^ 2 * 4) / (6 + 4 * x) ^ 2 =
          4 * x ^ 3 / ((1 + x) * (6 + 4 * x) ^ 2) := by field_simp; ring
      rw [this]; positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz) hz
  simp only [g] at this
  norm_num at this
  linarith

theorem log_upper_nonpos {z : ℝ} (hz : z ≤ 0) (hz1 : -1 < z) :
    z ^ 2 / 2 ≤ z - Real.log (1 + z) := by
  let g : ℝ → ℝ := fun z => z - Real.log (1 + z) - z ^ 2 / 2
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt g (1 - 1 / (1 + x) - 2 * x / 2) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 x := (hasDerivAt_id x).const_add 1
    have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) (2 * x / 2) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).div_const 2
    exact ((hasDerivAt_id x).fun_sub (h1.log (by linarith))).fun_sub h3
  have hm : AntitoneOn g (Set.Ioc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Ioc] at hx
      exact (hd x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      rw [(hd x hx.1).deriv]
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have : 1 - 1 / (1 + x) - 2 * x / 2 = -(x ^ 2 / (1 + x)) := by field_simp; ring
      rw [this]
      exact neg_nonpos.2 (by positivity)
  have := hm ⟨hz1, hz⟩ ⟨by norm_num, le_rfl⟩ hz
  simp only [g] at this
  norm_num at this
  linarith

/-- The pointwise scalar inequality, reduced to two polynomial inequalities. -/
theorem pointwise {P K L z : ℝ} (hz1 : -1 < z)
    (h1 : 0 ≤ z → (P * (1 + z) ^ 2 + K * (1 + z) + L) * (6 + 4 * z) ≤ 3 * (1 + z) ^ 2)
    (h2 : z ≤ 0 → 2 * (P * (1 + z) ^ 2 + K * (1 + z) + L) ≤ (1 + z) ^ 2) :
    P * z ^ 2 + K * (z ^ 2 / (1 + z)) + L * (z ^ 2 / (1 + z) ^ 2) ≤ z - Real.log (1 + z) := by
  have hz : 0 < 1 + z := by linarith
  have e : P * z ^ 2 + K * (z ^ 2 / (1 + z)) + L * (z ^ 2 / (1 + z) ^ 2) =
      z ^ 2 * ((P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2) := by field_simp
  rw [e]
  rcases le_total 0 z with h | h
  · refine le_trans ?_ (log_upper_nonneg h)
    have h6 : 0 < 6 + 4 * z := by linarith
    have : (P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2 ≤ 3 / (6 + 4 * z) := by
      rw [div_le_div_iff₀ (by positivity) h6]; exact h1 h
    calc _ ≤ z ^ 2 * (3 / (6 + 4 * z)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  · refine le_trans ?_ (log_upper_nonpos h hz1)
    have : (P * (1 + z) ^ 2 + K * (1 + z) + L) / (1 + z) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [h2 h]
    calc _ ≤ z ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring

/-- The quadratic elimination of `W, W1`. -/
theorem quad_elim {V W W1 W3 B D γ : ℝ} (hq : ∀ c : ℝ, 0 ≤ V - c * W1 + c ^ 2 * W3)
    (hB : 0 < B) (hD : 0 < D) (hγ : 0 < γ) (h3 : W3 ≤ γ * W) :
    -(B ^ 2 * γ / D * V) ≤ D * W + B * W1 := by
  have h := hq (-(D / (B * γ)))
  have e : D * W + B * W1 + B ^ 2 * γ / D * V =
      B ^ 2 * γ / D * (V - (-(D / (B * γ))) * W1 + (-(D / (B * γ))) ^ 2 * W3) +
        D / γ * (γ * W - W3) := by
    field_simp; ring
  have h1 : 0 ≤ B ^ 2 * γ / D * (V - (-(D / (B * γ))) * W1 + (-(D / (B * γ))) ^ 2 * W3) :=
    mul_nonneg (by positivity) h
  have h2 : 0 ≤ D / γ * (γ * W - W3) := mul_nonneg (by positivity) (sub_nonneg.2 h3)
  linarith

theorem const_bounds {k : ℝ} (hk : 0 ≤ k) : ∃ A2 B D : ℝ, A2 = ((k + 2 + 1) / (k + 2 + 2)) ^ 2 ∧
    0 < B ∧ 0 < D ∧
    (2 * k + 5) / (96 * (k + 1)) = (2 * k + 7) / (96 * (k + 2)) * (B + A2) ∧
    (2 * k + 5) / (96 * (k + 1)) * (1 - 2 / (k + 2 + 2)) =
      (2 * k + 7) / (96 * (k + 2)) * (D + A2) ∧
    (2 * k + 7) / (96 * (k + 2)) * (B ^ 2 * 1 / D) ≤ 181 / 1000 ∧
    (2 * k + 7) / (96 * (k + 2)) * (A2 * ((3 * (k + 2) + 4) / (k + 2 + 1))) ≤ 137 / 2000 ∧
    (2 * k + 7) / (96 * (k + 2)) * A2 ≤ 209 / 10000 := by
  set A2 : ℝ := ((k + 2 + 1) / (k + 2 + 2)) ^ 2 with hA2
  set B : ℝ := (4 * (k + 2) ^ 3 + 11 * (k + 2) ^ 2 + 9 * (k + 2) + 3) /
    ((k + 4) ^ 2 * (k + 1) * (2 * k + 7)) with hB
  set D : ℝ := ((k + 2) ^ 2 + 5 * (k + 2) + 3) / ((k + 4) ^ 2 * (k + 1) * (2 * k + 7)) with hD
  set c : ℝ := (2 * k + 7) / (96 * (k + 2)) with hc
  set c' : ℝ := (2 * k + 5) / (96 * (k + 1)) with hc'
  have r1 : c' = c * (B + A2) := by
    rw [hc, hc', hB, hA2]; field_simp; ring
  have r2 : c' * (1 - 2 / (k + 2 + 2)) = c * (D + A2) := by
    rw [hc, hc', hD, hA2]; field_simp; ring
  have b1 : c * (B ^ 2 * 1 / D) ≤ 181 / 1000 := by
    have : c * (B ^ 2 * 1 / D) = (4 * (k + 2) ^ 3 + 11 * (k + 2) ^ 2 + 9 * (k + 2) + 3) ^ 2 /
        (96 * (k + 2) * (k + 4) ^ 2 * (k + 1) * ((k + 2) ^ 2 + 5 * (k + 2) + 3)) := by
      rw [hc, hB, hD]; field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num), ← sub_nonneg]
    ring_nf
    positivity
  have b2 : c * (A2 * ((3 * (k + 2) + 4) / (k + 2 + 1))) ≤ 137 / 2000 := by
    have : c * (A2 * ((3 * (k + 2) + 4) / (k + 2 + 1))) =
        (2 * k + 7) * (k + 3) * (3 * k + 10) / (96 * (k + 2) * (k + 4) ^ 2) := by
      rw [hc, hA2]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num), ← sub_nonneg]
    ring_nf
    positivity
  have b3 : c * A2 ≤ 209 / 10000 := by
    have : c * A2 = (2 * k + 7) * (k + 3) ^ 2 / (96 * (k + 2) * (k + 4) ^ 2) := by
      rw [hc, hA2]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num), ← sub_nonneg]
    ring_nf
    positivity
  exact ⟨A2, B, D, rfl, by positivity, by positivity, r1, r2, b1, b2, b3⟩

theorem poly_bounds {z : ℝ} (hz1 : -(1 / 4) ≤ z) (hz2 : z ≤ 1) :
    (0 ≤ z → (181 / 1000 * (1 + z) ^ 2 + 137 / 2000 * (1 + z) + 209 / 10000) * (6 + 4 * z) ≤
      3 * (1 + z) ^ 2) ∧
    (z ≤ 0 → 2 * (181 / 1000 * (1 + z) ^ 2 + 137 / 2000 * (1 + z) + 209 / 10000) ≤
      (1 + z) ^ 2) := by
  refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
  nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))]

variable {m : ℕ} {p : MvPolynomial (Fin (m + 2)) ℝ}

/-- The scalar data of one elimination: numbers `ζ_j ∈ [-1/n, 1 - 1/n]` that carry the logarithmic
gain and the parts of `UU p` coming from the eliminated variable. -/
theorem step_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ ζ : Fin (m + 2) → ℝ, (∀ j, -(1 / ((m : ℝ) + 2)) ≤ ζ j ∧ ζ j ≤ 1 - 1 / ((m : ℝ) + 2)) ∧
      ∑ j, (ζ j - Real.log (1 + ζ j)) =
        Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
          ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) ∧
      ∃ W W1 W3 : ℝ, (∀ c : ℝ, 0 ≤ ∑ j, ζ j ^ 2 - c * W1 + c ^ 2 * W3) ∧
        W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
        (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
        UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + W1 +
          (3 * m + 4) / (m + 1) * ∑ j, ζ j ^ 2 / (1 + ζ j) + ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2) := by
  classical
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hZ : 0 < eval (ww m) p :=
    h.pos _ ww_nonneg ⟨(0 : Fin (m + 1)).succ, by rw [ww_succ]; exact zero_lt_one⟩
  set Z := eval (ww m) p with hZdef
  set ϑ := h.rts 0 (ww m) with hϑ
  have hzero := h.eval_eq 0 (ww m) 0
  simp only [zero_mul, add_zero, zero_add] at hzero
  have hϑpos : ∀ r, 0 < ϑ r := by
    intro r
    refine lt_of_le_of_ne (h.le_rts 0 (ww m) ww_nonneg r) fun h0 => hZ.ne' ?_
    rw [hZdef]
    change eval (fun j => ww m j) p = 0
    rw [hzero, Finset.prod_eq_zero (Finset.mem_univ r) h0.symm, mul_zero]
  obtain ⟨d1, d2, -⟩ := h.derivs 0 (ww m) fun r => (hϑpos r).ne'
  rw [← hZdef, ← hϑ] at d1 d2
  have hsum : ∑ r, (ϑ r)⁻¹ = ((m : ℝ) + 2) / (m + 1) := by
    rw [hlam, mul_comm] at d1
    exact (mul_left_cancel₀ hZ.ne' d1).symm
  set a : ℝ := ((m : ℝ) + 1) / (m + 2) with ha
  have ha0 : 0 < a := by positivity
  have hainv : ((m : ℝ) + 2) / (m + 1) = a⁻¹ := by rw [ha, inv_div]
  have ha1 : 1 - 1 / ((m : ℝ) + 2) = a := by rw [ha]; field_simp; ring
  rw [hainv] at hsum
  let ζ : Fin (m + 2) → ℝ := fun j => a * (ϑ j)⁻¹ - (1 - a)
  have h1ζ : ∀ j, 1 + ζ j = a * (1 + (ϑ j)⁻¹) := fun j => by simp only [ζ]; ring
  have hinv : ∀ j, 0 < (ϑ j)⁻¹ := fun j => inv_pos.2 (hϑpos j)
  have h1pos : ∀ j, 0 < 1 + ζ j := fun j => by
    rw [h1ζ]; exact mul_pos ha0 (by linarith [hinv j])
  have hcard : ((Fintype.card (Fin (m + 2)) : ℕ) : ℝ) = (m : ℝ) + 2 := by simp
  have hna : ((m : ℝ) + 2) * (1 - a) = 1 := by rw [ha]; field_simp; ring
  have hsζ : ∑ j, ζ j = 0 := by
    simp only [ζ]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, hna, mul_inv_cancel₀ ha0.ne', sub_self]
  -- values at the all-ones point
  have hone : (fun j => ww m j + 1 * (Pi.single 0 1 : Fin (m + 2) → ℝ) j) = fun _ => 1 := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp
  have hp1 : eval (fun _ => 1) p = Z * ∏ j, (1 + (ϑ j)⁻¹) := by
    have h1 := h.eval_eq 0 (ww m) 1
    rw [hone] at h1
    have h2 : Z = eval (Pi.single 0 1) p * ∏ r, ϑ r := hzero
    rw [h1, h2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by have := (hϑpos r).ne'; field_simp; ring
  -- logarithmic derivatives at the all-ones point
  have hones : ∀ j : Fin (m + 2), (0 : ℝ) ≤ (fun _ => 1 : Fin (m + 2) → ℝ) j :=
    fun _ => zero_le_one
  have hprods : ∀ t : ℝ, ∏ r, (t + h.rts 0 (fun _ => 1) r) = ∏ r, (t + (1 + ϑ r)) := by
    intro t
    have h1 := h.eval_eq 0 (fun _ => 1) t
    have h2 := h.eval_eq 0 (ww m) (t + 1)
    have h3 : (fun j => ww m j + (t + 1) * (Pi.single 0 1 : Fin (m + 2) → ℝ) j) =
        fun j => (fun _ => 1 : Fin (m + 2) → ℝ) j + t * (Pi.single 0 1 : Fin (m + 2) → ℝ) j := by
      funext j
      have := congrFun hone j
      simp only [one_mul] at this ⊢
      linear_combination this
    rw [h3, h1] at h2
    have := mul_left_cancel₀ (h.lead_pos 0).ne' h2
    rw [this]
    exact Finset.prod_congr rfl fun r _ => by ring
  have hpoly : ∏ r, (Polynomial.X + Polynomial.C (h.rts 0 (fun _ => 1) r)) =
      ∏ r, (Polynomial.X + Polynomial.C (1 + ϑ r)) := by
    refine Polynomial.funext fun t => ?_
    simpa [Polynomial.eval_prod] using hprods t
  have hpos1 : ∀ r, 0 < h.rts 0 (fun _ => 1) r :=
    h.rts_pos 0 _ hones zero_lt_one
  obtain ⟨q1, q2, -⟩ := derivs_prod Finset.univ (h.rts 0 (fun _ => 1)) fun r _ => (hpos1 r).ne'
  obtain ⟨q1', q2', -⟩ := derivs_prod Finset.univ (fun r => 1 + ϑ r)
    fun r _ => by have := hϑpos r; positivity
  have hP0 : (∏ r, (Polynomial.X + Polynomial.C (1 + ϑ r))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
    have := hϑpos r
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; positivity
  rw [hpoly] at q1 q2
  have s1 := mul_left_cancel₀ hP0 (q1.symm.trans q1')
  have s2 := mul_left_cancel₀ hP0 (q2.symm.trans q2')
  rw [s1] at s2
  have s2 := sub_right_injective s2
  obtain ⟨l1, l2⟩ := h.lg_eq 0 (fun _ => 1) hones zero_lt_one
  rw [s1] at l1
  rw [s2] at l2
  let u : Fin (m + 2) → ℝ := fun j => (1 + ζ j)⁻¹
  have hu : ∀ j, (1 + ϑ j)⁻¹ = 1 - a * u j := by
    intro j
    simp only [u]
    rw [h1ζ]
    have := hϑpos j
    field_simp; ring
  have e1 : lg p 0 (fun _ => 1) = (m + 2) - a * ∑ j, u j := by
    rw [l1]; simp_rw [hu]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, mul_one]
  have e2 : gg p 0 (fun _ => 1) = (m + 2) - 2 * a * ∑ j, u j + a ^ 2 * ∑ j, u j ^ 2 := by
    rw [l2]; simp_rw [hu]
    have : ∀ j, (1 - a * u j) ^ 2 = 1 - 2 * a * u j + a ^ 2 * u j ^ 2 := fun j => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have e3 : ∑ j, ζ j ^ 2 / (1 + ζ j) = ∑ j, u j - (m + 2) := by
    have : ∀ j, ζ j ^ 2 / (1 + ζ j) = ζ j - 1 + u j := fun j => by
      have := (h1pos j).ne'
      simp only [u]; field_simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsζ, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
    ring
  have e4 : ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 = (m + 2) - 2 * ∑ j, u j + ∑ j, u j ^ 2 := by
    have : ∀ j, ζ j ^ 2 / (1 + ζ j) ^ 2 = 1 - 2 * u j + u j ^ 2 := fun j => by
      have := (h1pos j).ne'
      simp only [u]; field_simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have e5 : ∑ j, ζ j ^ 2 = 1 - a ^ 2 * (eval (ww m) (pderiv 0 (pderiv 0 p)) / Z) -
      1 / (m + 2) := by
    have : ∀ j, ζ j ^ 2 = a ^ 2 * (ϑ j)⁻¹ ^ 2 - 2 * a * (1 - a) * (ϑ j)⁻¹ + (1 - a) ^ 2 :=
      fun j => by simp only [ζ]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hsum, d2, hsum,
      mul_div_cancel_left₀ _ hZ.ne']
    have h5 : 1 / ((m : ℝ) + 2) = 1 - a := by linarith
    have h6 : ((m : ℝ) + 2) * (1 - a) ^ 2 = 1 - a := by
      rw [sq, ← mul_assoc, hna, one_mul]
    rw [h5, h6]
    field_simp
    ring
  refine ⟨ζ, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := mul_pos ha0 (hinv j)
    simp only [ζ]; linarith
  · have h1 : (ϑ j)⁻¹ ≤ a⁻¹ := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun r => (ϑ r)⁻¹) (fun r _ => (hinv r).le)
        (Finset.mem_univ j)
    have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [mul_inv_cancel₀ ha0.ne'] at h2
    simp only [ζ]; linarith
  · have hq1 : eval (fun _ => 1) (TPos.restr (pderiv 0 p)) = a⁻¹ * Z := by
      rw [TPos.eval_restr, ← hainv, ← hlam]; rfl
    have hsumlog : ∑ j, Real.log (1 + ζ j) =
        (m + 2) * Real.log a + ∑ j, Real.log (1 + (ϑ j)⁻¹) := by
      have : ∀ j, Real.log (1 + ζ j) = Real.log a + Real.log (1 + (ϑ j)⁻¹) := fun j => by
        rw [h1ζ, Real.log_mul ha0.ne' (by linarith [hinv j])]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [Finset.sum_sub_distrib, hsζ, hsumlog, hq1, hp1, Real.log_mul (inv_ne_zero ha0.ne') hZ.ne',
      Real.log_inv, Real.log_mul hZ.ne' (Finset.prod_ne_zero_iff.2 fun j _ => by
        linarith [hinv j]), Real.log_prod fun j _ => by linarith [hinv j]]
    ring
  · obtain ⟨W, W1, W3, f1, f2, f3, f4, f5, f6⟩ := elim_data h hlam
    refine ⟨W, W1, W3, fun c => ?_, f2, f3, f4, f5, f6.trans_eq ?_⟩
    · rw [e5]; exact f1 c
    · rw [← ha, hainv, e1, e2, e3, e4]
      set S := ∑ j, u j
      set S2 := ∑ j, u j ^ 2
      rw [ha]
      field_simp
      ring

/-- One elimination under the normalization `∂_0 p (w) = (n / (n - 1)) p (w)`. -/
theorem step (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    cc (m + 2) * UU p ≤
      Real.log (eval (fun _ => 1) (TPos.restr (pderiv 0 p))) - Real.log (eval (fun _ => 1) p) -
        ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2)) +
          cc (m + 1) * UU (TPos.restr (pderiv 0 p)) := by
  obtain ⟨ζ, hζ, hlog, W, W1, W3, f1, f2, f3, f4, f5, f6⟩ := step_data h hlam
  rw [← hlog]
  set Uq := UU (TPos.restr (pderiv 0 p))
  set V := ∑ j, ζ j ^ 2 with hV
  have main : ∀ P K L : ℝ,
      (∀ z : ℝ, -(1 / ((m : ℝ) + 2)) ≤ z → z ≤ 1 - 1 / ((m : ℝ) + 2) →
        (0 ≤ z → (P * (1 + z) ^ 2 + K * (1 + z) + L) * (6 + 4 * z) ≤ 3 * (1 + z) ^ 2) ∧
        (z ≤ 0 → 2 * (P * (1 + z) ^ 2 + K * (1 + z) + L) ≤ (1 + z) ^ 2)) →
      P * V + K * ∑ j, ζ j ^ 2 / (1 + ζ j) + L * ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 ≤
        ∑ j, (ζ j - Real.log (1 + ζ j)) := by
    intro P K L hPKL
    rw [hV, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨g1, g2⟩ := hPKL _ (hζ j).1 (hζ j).2
    refine pointwise ?_ g1 g2
    have : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    linarith [(hζ j).1]
  have hΦ : 0 ≤ ∑ j, ζ j ^ 2 / (1 + ζ j) := Finset.sum_nonneg fun j _ => by
    have : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    exact div_nonneg (sq_nonneg _) (by linarith [(hζ j).1])
  have hΨ : 0 ≤ ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
  set Φ := ∑ j, ζ j ^ 2 / (1 + ζ j)
  set Ψ := ∑ j, ζ j ^ 2 / (1 + ζ j) ^ 2
  match m, f3, f4 with
  | 0, _, f4 =>
    obtain ⟨rfl, rfl⟩ := f4 rfl
    have hW1 : W1 = 0 := by
      by_contra hne
      have := f1 ((V + 1) / W1)
      rw [div_mul_cancel₀ _ hne] at this
      linarith
    subst hW1
    have := main 0 (1 / 8) (1 / 32) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      exact ⟨fun hz => by nlinarith, fun hz => by nlinarith⟩)
    have c2 : cc (0 + 2) = 1 / 8 := cc_two
    have c1 : cc (0 + 1) = 0 := cc_one
    rw [c2, c1]
    norm_num at f6 this ⊢
    linarith
  | 1, f3, _ =>
    have h3 := f3 rfl
    have hq := quad_elim (B := 88 / 45) (D := 16 / 45) (γ := 1 / 2) (W := W) f1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith)
    have := main (121 / 432) (35 / 432) (5 / 216) (by
      intro z hz1 hz2
      norm_num at hz1 hz2
      refine ⟨fun hz => ?_, fun hz => by nlinarith⟩
      nlinarith [mul_nonneg hz (sub_nonneg.2 hz2), mul_nonneg hz (mul_nonneg hz (sub_nonneg.2 hz2))])
    have c3 : cc (1 + 2) = 5 / 96 := by have := cc_add_three 0; norm_num at this ⊢; exact this
    have c2 : cc (1 + 1) = 1 / 8 := cc_two
    rw [c3, c2]
    norm_num at f5 f6 hq this ⊢
    linarith
  | k + 2, _, _ =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have c1 : cc (k + 2 + 2) = (2 * k + 7) / (96 * (k + 2)) := by
      have := cc_add_three (k + 1); push_cast at this
      rw [show k + 2 + 2 = k + 1 + 3 from rfl, this]; congr 1 <;> ring
    have c2 : cc (k + 2 + 1) = (2 * k + 5) / (96 * (k + 1)) := cc_add_three k
    rw [c1, c2]
    push_cast at f5 f6 main ⊢
    obtain ⟨A2, B, D, hA2, hB, hD, r1, r2, b1, b2, b3⟩ := const_bounds hk
    rw [← hA2] at f6
    have hq := quad_elim (B := B) (D := D) (γ := 1) (W := W) f1 hB hD one_pos (by linarith)
    have hc0 : (0 : ℝ) < (2 * k + 7) / (96 * (k + 2)) := by positivity
    have hc0' : (0 : ℝ) < (2 * k + 5) / (96 * (k + 1)) := by positivity
    set c : ℝ := (2 * k + 7) / (96 * (k + 2))
    set c' : ℝ := (2 * k + 5) / (96 * (k + 1))
    have := main (181 / 1000) (137 / 2000) (209 / 10000) (by
      intro z hz1 hz2
      have h4 : 1 / ((k : ℝ) + 2 + 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h5 : 0 < 1 / ((k : ℝ) + 2 + 2) := by positivity
      exact poly_bounds (by linarith) (by linarith))
    have g1 := mul_le_mul_of_nonneg_left f5 hc0'.le
    have g2 := mul_le_mul_of_nonneg_left f6 hc0.le
    have g3 := mul_le_mul_of_nonneg_left hq hc0.le
    have g4 := mul_le_mul_of_nonneg_right b1 hV0
    have g5 := mul_le_mul_of_nonneg_right b2 hΦ
    have g6 := mul_le_mul_of_nonneg_right b3 hΨ
    have g7 : c' * ((1 - 2 / ((k : ℝ) + 2 + 2)) * W + W1) =
        c * A2 * (W + W1) + c * (D * W + B * W1) := by
      calc _ = c' * (1 - 2 / ((k : ℝ) + 2 + 2)) * W + c' * W1 := by ring
        _ = _ := by rw [r2, r1]; ring
    rw [g7] at g1
    have g8 : c * (A2 * (W + W1 + (3 * ((k : ℝ) + 2) + 4) / (k + 2 + 1) * Φ + Ψ)) =
        c * A2 * (W + W1) + c * (A2 * ((3 * ((k : ℝ) + 2) + 4) / (k + 2 + 1))) * Φ +
          c * A2 * Ψ := by ring
    rw [g8] at g2
    have g9 : c * -(B ^ 2 * 1 / D * V) = -(c * (B ^ 2 * 1 / D) * V) := by ring
    rw [g9] at g3
    linarith

end BapatGurvitsStability
