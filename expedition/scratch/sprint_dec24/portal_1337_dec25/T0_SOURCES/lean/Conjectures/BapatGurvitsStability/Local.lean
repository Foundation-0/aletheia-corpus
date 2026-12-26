import Conjectures.BapatGurvitsStability.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bapat–Gurvits stability: second-order data of a stable form

`lg p i x = ∂_i log p (x)` and `gg p i x = -∂_i² log p (x)`.  For `TPos d p` these are the sums of
`1 / θ_r` and `1 / θ_r²` over the roots.  Convexity over the roots gives

* `lg_tangent`: the tangent inequality for `lg p i` on segments of the orthant;
* `gg_tangent`: the tangent inequality for `3 M lg p i - gg p i` where `x i ≥ 1 / M`;
* `lg_second`: nonnegativity of the second derivative of `lg p i` in directions that point into
  the orthant, in polynomial form.
-/

namespace BapatGurvitsStability

open MvPolynomial

variable {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- `∂_i log p` at `x`. -/
noncomputable def lg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  eval x (pderiv i p) / eval x p

/-- `-∂_i² log p` at `x`. -/
noncomputable def gg (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  lg p i x ^ 2 - eval x (pderiv i (pderiv i p)) / eval x p

namespace TPos

theorem rts_pos (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i)
    (r : Fin d) : 0 < h.rts i x r := hi.trans_le (h.le_rts i x hx r)

theorem lg_eq (h : TPos d p) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 0 < x i) :
    lg p i x = ∑ r, (h.rts i x r)⁻¹ ∧ gg p i x = ∑ r, (h.rts i x r)⁻¹ ^ 2 := by
  have hp := (h.pos x hx ⟨i, hi⟩).ne'
  obtain ⟨h1, h2, -⟩ := h.derivs i x fun r => (h.rts_pos i x hx hi r).ne'
  have h3 : lg p i x = ∑ r, (h.rts i x r)⁻¹ := by
    unfold lg; rw [h1]; field_simp
  refine ⟨h3, ?_⟩
  unfold gg
  rw [h3, h2]; field_simp; ring

theorem comb_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {P Q : Fin n → ℝ}
    (hP : ∀ j, 0 ≤ P j) (hQ : ∀ j, 0 ≤ Q j) (j : Fin n) : 0 ≤ u * P j + v * Q j :=
  add_nonneg (mul_nonneg hu (hP j)) (mul_nonneg hv (hQ j))

/-- `lg p i` is convex on segments of the orthant. -/
theorem lg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) (hPi : 0 < P i) (hQi : 0 < Q i) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) :
    lg p i (fun j => u * P j + v * Q j) ≤ u * lg p i P + v * lg p i Q := by
  have hxi : 0 < u * P i + v * Q i := by
    rcases hu.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 hPi) (mul_nonneg hv hQi.le)
    · rw [← h1] at huv ⊢; simp at huv; rw [huv]; simpa using hQi
  have hx := comb_nonneg hu hv hP hQ
  rw [(h.lg_eq i _ hx hxi).1, (h.lg_eq i P hP hPi).1, (h.lg_eq i Q hQ hQi).1]
  refine h.sum_rts_le i P Q hu hv huv (fun θ => θ⁻¹) (fun θ => -(θ⁻¹) ^ 2) (Set.Ioi 0) ?_ ?_
    (h.rts_pos i _ hx hxi) (h.rts_pos i P hP hPi) (h.rts_pos i Q hQ hQi)
  · intro a ha b hb
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have : b⁻¹ - (a⁻¹ + -(a⁻¹) ^ 2 * (b - a)) = b⁻¹ * (a⁻¹) ^ 2 * (b - a) ^ 2 := by
      field_simp; ring
    have h2 : 0 ≤ b⁻¹ * (a⁻¹) ^ 2 * (b - a) ^ 2 := by positivity
    linarith
  · intro a ha b hb hab
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have h1 : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha' hab
    have h2 : 0 < b⁻¹ := inv_pos.2 hb'
    nlinarith

/-- `3 M lg p i - gg p i` is convex on segments of the part `x i ≥ 1 / M` of the orthant. -/
theorem gg_seg (h : TPos d p) (i : Fin n) (P Q : Fin n → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hQ : ∀ j, 0 ≤ Q j) {M : ℝ} (hM : 0 < M) (hPi : M⁻¹ ≤ P i) (hQi : M⁻¹ ≤ Q i) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    3 * M * lg p i (fun j => u * P j + v * Q j) - gg p i (fun j => u * P j + v * Q j) ≤
      u * (3 * M * lg p i P - gg p i P) + v * (3 * M * lg p i Q - gg p i Q) := by
  have hM' : 0 < M⁻¹ := inv_pos.2 hM
  have hxi : M⁻¹ ≤ u * P i + v * Q i := by
    have h1 := mul_le_mul_of_nonneg_left hPi hu
    have h2 := mul_le_mul_of_nonneg_left hQi hv
    have h3 : u * M⁻¹ + v * M⁻¹ = M⁻¹ := by rw [← add_mul, huv, one_mul]
    linarith
  have hx := comb_nonneg hu hv hP hQ
  have key : ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → M⁻¹ ≤ y i →
      3 * M * lg p i y - gg p i y =
        ∑ r, (3 * M * (h.rts i y r)⁻¹ - (h.rts i y r)⁻¹ ^ 2) := by
    intro y hy hyi
    obtain ⟨h1, h2⟩ := h.lg_eq i y hy (hM'.trans_le hyi)
    rw [h1, h2, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [key _ hx hxi, key P hP hPi, key Q hQ hQi]
  have hinv : ∀ a : ℝ, M⁻¹ ≤ a → 0 < a⁻¹ ∧ a⁻¹ ≤ M := by
    intro a ha
    have h0 := hM'.trans_le ha
    exact ⟨inv_pos.2 h0, (inv_le_comm₀ h0 hM).2 ha⟩
  refine h.sum_rts_le i P Q hu hv huv (fun θ => 3 * M * θ⁻¹ - θ⁻¹ ^ 2)
    (fun θ => -(3 * M * θ⁻¹ ^ 2 - 2 * θ⁻¹ ^ 3)) (Set.Ici M⁻¹) ?_ ?_
    (fun r => hxi.trans (h.le_rts i _ hx r)) (fun r => hPi.trans (h.le_rts i P hP r))
    (fun r => hQi.trans (h.le_rts i Q hQ r))
  · intro a ha b hb
    have ha0 : 0 < a := hM'.trans_le ha
    have hb0 : 0 < b := hM'.trans_le hb
    obtain ⟨ha1, ha2⟩ := hinv a ha
    obtain ⟨hb1, hb2⟩ := hinv b hb
    have h1 : (3 * M * b⁻¹ - b⁻¹ ^ 2) -
        (3 * M * a⁻¹ - a⁻¹ ^ 2 + -(3 * M * a⁻¹ ^ 2 - 2 * a⁻¹ ^ 3) * (b - a)) =
        (a⁻¹ - b⁻¹) ^ 2 * b * (3 * M - 2 * a⁻¹ - b⁻¹) := by
      field_simp; ring
    have h2 : 0 ≤ (a⁻¹ - b⁻¹) ^ 2 * b * (3 * M - 2 * a⁻¹ - b⁻¹) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := hinv a ha
    obtain ⟨hb1, hb2⟩ := hinv b hb
    have h1 : b⁻¹ ≤ a⁻¹ := inv_anti₀ (hM'.trans_le ha) hab
    set s := a⁻¹
    set t := b⁻¹
    have h3 : (3 * M * s ^ 2 - 2 * s ^ 3) - (3 * M * t ^ 2 - 2 * t ^ 3) =
      (s - t) * (3 * M * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2)) := by ring
    have h4 : 0 ≤ 3 * M * (s + t) - 2 * (s ^ 2 + s * t + t ^ 2) := by
      nlinarith [mul_nonneg ha1.le (sub_nonneg.2 ha2), mul_nonneg hb1.le (sub_nonneg.2 hb2),
        mul_nonneg ha1.le (sub_nonneg.2 hb2), mul_nonneg hb1.le (sub_nonneg.2 ha2)]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h4]

end TPos

theorem hasDerivAt_eval_line (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => eval (fun j => x j + s * v j) F) (∑ j, v j * eval x (pderiv j F))
      0 := by
  have h := (line F x v).hasDerivAt 0
  have h1 : (fun s : ℝ => (line F x v).eval s) = fun s => eval (fun j => x j + s * v j) F := by
    funext s; rw [eval_line]
  rw [derivative_line, Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_line, zero_mul, add_zero] at h
  exact h

/-- A chord inequality and differentiability give the tangent inequality. -/
theorem tangent_of_chord {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ (1 - s) * f 0 + s * f 1) : f 0 + D ≤ f 1 := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 hf).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
  have h2 : D ≤ f 1 - f 0 := by
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    have := hc s ⟨hs.1.le, hs.2.le⟩
    rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs.1]
    linarith
  linarith

/-- Derivative along `v` of `p` at `x`. -/
noncomputable def dv (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ j, v j * eval x (pderiv j F)

/-- Second derivative along `v`. -/
noncomputable def dv2 (v : Fin n → ℝ) (x : Fin n → ℝ) (F : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ j, v j * dv v x (pderiv j F)

theorem hasDerivAt_lg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => lg p i (fun j => x j + s * v j))
      ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2) 0 := by
  have := (hasDerivAt_eval_line (pderiv i p) x v).fun_div (hasDerivAt_eval_line p x v)
    (by simpa using hp)
  simpa [lg, dv] using this

theorem hasDerivAt_gg {x v : Fin n → ℝ} (i : Fin n) (hp : eval x p ≠ 0) :
    HasDerivAt (fun s : ℝ => gg p i (fun j => x j + s * v j))
      (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2) 0 := by
  have h1 := (hasDerivAt_lg (v := v) i hp).fun_pow 2
  have h2 := (hasDerivAt_eval_line (pderiv i (pderiv i p)) x v).fun_div
    (hasDerivAt_eval_line p x v) (by simpa using hp)
  have := h1.fun_sub h2
  simpa [gg, dv] using this

namespace TPos

theorem lg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) (hi : 0 < x i) (hi' : 0 < x i + v i) :
    lg p i x + (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) / eval x p ^ 2 ≤
      lg p i (fun j => x j + v j) := by
  have hp := (h.pos x hx ⟨i, hi⟩).ne'
  have := tangent_of_chord (hasDerivAt_lg (v := v) i hp) (by
    intro s hs
    have := h.lg_seg i x (fun j => x j + v j) hx hxv hi hi' (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h1 : (fun j => (1 - s) * x j + s * (x j + v j)) = fun j => x j + s * v j := by
      funext j; ring
    rw [h1] at this
    simpa using this)
  simpa using this

theorem gg_tangent (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hxv : ∀ j, 0 ≤ x j + v j) {M : ℝ} (hM : 0 < M) (hi : M⁻¹ ≤ x i) (hi' : M⁻¹ ≤ x i + v i) :
    3 * M * lg p i x - gg p i x +
      (3 * M * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (2 * lg p i x * ((dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) /
          eval x p ^ 2) -
        (dv v x (pderiv i (pderiv i p)) * eval x p - eval x (pderiv i (pderiv i p)) * dv v x p) /
          eval x p ^ 2)) ≤
      3 * M * lg p i (fun j => x j + v j) - gg p i (fun j => x j + v j) := by
  have hi0 : 0 < x i := (inv_pos.2 hM).trans_le hi
  have hp := (h.pos x hx ⟨i, hi0⟩).ne'
  have := tangent_of_chord
    (((hasDerivAt_lg (v := v) i hp).const_mul (3 * M)).fun_sub (hasDerivAt_gg (v := v) i hp)) (by
    intro s hs
    have := h.gg_seg i x (fun j => x j + v j) hx hxv hM hi hi' (sub_nonneg.2 hs.2) hs.1 (by ring)
    have h1 : (fun j => (1 - s) * x j + s * (x j + v j)) = fun j => x j + s * v j := by
      funext j; ring
    rw [h1] at this
    simpa using this)
  simpa using this

end TPos

theorem coeff_two_nonneg {R : Polynomial ℝ} (h0 : R.coeff 0 = 0) (h1 : R.coeff 1 = 0) {ε : ℝ}
    (hε : 0 < ε) (hR : ∀ s ∈ Set.Ioo 0 ε, 0 ≤ R.eval s) : 0 ≤ R.coeff 2 := by
  have h2 : R = Polynomial.X ^ 2 * R.divX.divX := by
    have e1 := R.divX_mul_X_add
    have e2 := R.divX.divX_mul_X_add
    rw [h0, map_zero, add_zero] at e1
    rw [Polynomial.coeff_divX, h1, map_zero, add_zero] at e2
    rw [← e2] at e1
    conv_lhs => rw [← e1]
    ring
  have h3 : ∀ s ∈ Set.Ioo 0 ε, 0 ≤ R.divX.divX.eval s := by
    intro s hs
    have := hR s hs
    rw [h2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact (mul_nonneg_iff_of_pos_left (pow_pos hs.1 2)).1 this
  have h4 : R.coeff 2 = R.divX.divX.eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX, Polynomial.coeff_divX]
  rw [h4]
  have ht : Filter.Tendsto (fun s => R.divX.divX.eval s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (R.divX.divX.eval 0)) :=
    (R.divX.divX.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using h3 s hs

theorem line_coeffs (F : MvPolynomial (Fin n) ℝ) (x v : Fin n → ℝ) :
    (line F x v).coeff 0 = eval x F ∧ (line F x v).coeff 1 = dv v x F ∧
      2 * (line F x v).coeff 2 = dv2 v x F := by
  have hev : ∀ q : MvPolynomial (Fin n) ℝ, (line q x v).coeff 0 = eval x q := by
    intro q; rw [Polynomial.coeff_zero_eq_eval_zero, eval_line]; simp
  have h1 : ∀ q : MvPolynomial (Fin n) ℝ, (line q x v).coeff 1 = dv v x q := by
    intro q
    have := congrArg (fun R : Polynomial ℝ => R.coeff 0) (derivative_line q x v)
    simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      hev] at this
    simpa [dv] using this
  refine ⟨hev F, h1 F, ?_⟩
  have := congrArg (fun R : Polynomial ℝ => R.coeff 1) (derivative_line F x v)
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    h1] at this
  rw [dv2, ← this]
  norm_num
  ring

/-- Nonnegativity of the second derivative of `lg p i` at `x` in a direction `v` pointing into the
orthant. -/
theorem TPos.lg_second (h : TPos d p) (i : Fin n) (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hi : 0 < x i) {ε : ℝ} (hε : 0 < ε)
    (hv : ∀ s ∈ Set.Ioo 0 ε, (∀ j, 0 ≤ x j + s * v j) ∧ 0 < x i + s * v i) :
    0 ≤ eval x p ^ 2 * dv2 v x (pderiv i p) - eval x p * eval x (pderiv i p) * dv2 v x p -
      2 * (dv v x (pderiv i p) * eval x p - eval x (pderiv i p) * dv v x p) * dv v x p := by
  have hp := h.pos x hx ⟨i, hi⟩
  obtain ⟨a0, a1, a2⟩ := line_coeffs p x v
  obtain ⟨b0, b1, b2⟩ := line_coeffs (pderiv i p) x v
  set Z := eval x p
  set K := dv v x (pderiv i p) * Z - eval x (pderiv i p) * dv v x p
  let R : Polynomial ℝ := Polynomial.C (Z ^ 2) * line (pderiv i p) x v -
    Polynomial.C (Z * eval x (pderiv i p)) * line p x v -
      Polynomial.C K * (Polynomial.X * line p x v)
  have r2 := coeff_two_nonneg (R := R) (ε := ε)
    (by simp only [R, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
          Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, zero_mul, a0, b0]; ring)
    (by simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          a0, a1, b1, K]; ring)
    hε (by
      intro s hs
      obtain ⟨hs1, hs2⟩ := hv s hs
      have h1 := h.lg_tangent i x (fun j => s * v j) hx hs1 hi hs2
      have e1 : ∀ F, dv (fun j => s * v j) x F = s * dv v x F := by
        intro F; simp only [dv, Finset.mul_sum, mul_assoc]
      have hq := h.pos _ hs1 ⟨i, hs2⟩
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        eval_line]
      rw [e1, e1] at h1
      unfold lg at h1
      rw [le_div_iff₀ hq] at h1
      have hZ : eval x p = Z := rfl
      have h2 : eval x (pderiv i p) / eval x p + (s * dv v x (pderiv i p) * eval x p -
          eval x (pderiv i p) * (s * dv v x p)) / eval x p ^ 2 =
          (Z * eval x (pderiv i p) + s * K) / Z ^ 2 := by
        simp only [K, hZ]; field_simp
      rw [h2, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 2)] at h1
      linarith)
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at r2
  rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_X_mul, a1] at r2
  norm_num at r2
  have : Z ^ 2 * dv2 v x (pderiv i p) - Z * eval x (pderiv i p) * dv2 v x p - 2 * K * dv v x p =
      2 * (Z ^ 2 * (line (pderiv i p) x v).coeff 2 -
        Z * eval x (pderiv i p) * (line p x v).coeff 2 - K * dv v x p) := by
    rw [← a2, ← b2]; ring
  rw [this]
  linarith

end BapatGurvitsStability
