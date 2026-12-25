import Conjectures.BapatGurvitsStability.Step
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Bapat–Gurvits stability: the capacity induction

`scale y p (z) = p (y_1 z_1, …, y_n z_n)`.  The main theorem `capacity` bounds the coefficient of
`z_1 ⋯ z_n` in a stable form `p` from below by `n! / n^n` times any lower bound of
`p (y) / ∏ y_i · exp (cc n · UU (scale y p))` over positive `y`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- Scaling of the variables. -/
noncomputable def scale {n : ℕ} (y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ := aeval (fun j => C (y j) * X j) p

theorem eval_scale {n : ℕ} (y x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (scale y p) = eval (fun j => y j * x j) p := by
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

theorem eval_map_scale {n : ℕ} (y : Fin n → ℝ) (z : Fin n → ℂ) (p : MvPolynomial (Fin n) ℝ) :
    eval z (map (algebraMap ℝ ℂ) (scale y p)) =
      eval (fun j => (y j : ℂ) * z j) (map (algebraMap ℝ ℂ) p) := by
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp

theorem pderiv_scale {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    pderiv i (scale y p) = C (y i) * scale y (pderiv i p) := by
  classical
  unfold scale
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul, aeval_X, pderiv_C_mul]
    by_cases hk : k = i
    · subst hk; simp; ring
    · rw [pderiv_X_of_ne hk]; simp; ring

theorem TPos.scale {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : TPos d p) {y : Fin n → ℝ}
    (hy : ∀ i, 0 < y i) : TPos d (scale y p) where
  hom := by
    have := h.hom.aeval (n := 1) (fun j => C (y j) * X j) fun j => by
      simpa using (isHomogeneous_C (Fin n) (y j)).mul (isHomogeneous_X ℝ j)
    simpa [BapatGurvitsStability.scale] using this
  stab := by
    intro z hz
    have := eval_map_scale y z p
    rw [this]
    refine h.stab _ fun i => ?_
    rw [Complex.im_ofReal_mul]
    exact mul_pos (hy i) (hz i)
  pos := by
    intro x hx ⟨i, hi⟩
    rw [eval_scale]
    exact h.pos _ (fun j => mul_nonneg (hy j).le (hx j)) ⟨i, mul_pos (hy i) hi⟩

theorem restr_scale {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (scale (Fin.cons a y) p) = scale y (TPos.restr p) := by
  unfold scale TPos.restr
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun l => ?_) k <;> simp

theorem restr_C_mul {n : ℕ} (a : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    TPos.restr (C a * p) = C a * TPos.restr p := by
  unfold TPos.restr; simp

theorem UU_C_mul {n : ℕ} {a : ℝ} (ha : a ≠ 0) (p : MvPolynomial (Fin n) ℝ) :
    UU (C a * p) = UU p := by
  unfold UU gg lg
  simp only [pderiv_C_mul, map_mul, eval_C, mul_div_mul_left _ _ ha]

/-- The exponent `(1, …, 1)`. -/
noncomputable def ones (n : ℕ) : Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single i 1

theorem ones_apply {n : ℕ} (j : Fin n) : ones n j = 1 := by
  simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem coeff_restr {n : ℕ} (e : Fin n →₀ ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr p).coeff e = p.coeff (e.cons 0) := by
  have key : TPos.restr p = Polynomial.coeff (MvPolynomial.finSuccEquiv ℝ n p) 0 := by
    unfold TPos.restr
    induction p using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | mul_X p k hp =>
      simp only [map_mul, hp, aeval_X, Polynomial.mul_coeff_zero]
      refine congrArg _ ?_
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  rw [← finSuccEquiv_coeff_coeff, key]

theorem coeff_step {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (TPos.restr (pderiv 0 p)).coeff (ones n) = p.coeff (ones (n + 1)) := by
  rw [coeff_restr, coeff_pderiv]
  have : Finsupp.cons 0 (ones n) + Finsupp.single 0 1 = ones (n + 1) := by
    ext j
    rw [ones_apply]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [ones_apply]
  rw [this]
  simp

theorem factorial_log {r : ℕ} (hr : 1 ≤ r) :
    Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) =
      Real.log ((r.factorial : ℝ) / (r : ℝ) ^ r) + r * Real.log ((r : ℝ) / (r + 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  rw [Nat.factorial_succ, div_pow]
  push_cast
  field_simp
  ring

/-- The capacity bound with the variance term. -/
theorem capacity : ∀ (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℝ), TPos (r + 1) p → ∀ b : ℝ,
    (∀ y : Fin (r + 1) → ℝ, (∀ i, 0 < y i) →
      b ≤ Real.log (eval y p) - ∑ i, Real.log (y i) + cc (r + 1) * UU (scale y p)) →
    0 < p.coeff (ones (r + 1)) ∧
      b + Real.log (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
        Real.log (p.coeff (ones (r + 1))) := by
  intro r
  induction r with
  | zero =>
    intro p h b hb
    have h1 := hb (fun _ => 1) fun _ => one_pos
    have hp := h.pos (fun _ => 1) (fun _ => zero_le_one) ⟨0, zero_lt_one⟩
    have h0 : (pderiv 0 p).IsHomogeneous 0 := by simpa using IsHomogeneous.pderiv (i := 0) h.hom
    have h2 : eval (fun _ => 1) p = p.coeff (ones (0 + 1)) := by
      have h3 := euler_one h.hom
      rw [Fin.sum_univ_one] at h3
      have h4 : p.coeff (ones (0 + 1)) = (pderiv 0 p).coeff 0 := by
        rw [coeff_pderiv]
        have : ones (0 + 1) = 0 + Finsupp.single 0 1 := by simp [ones]
        rw [this]; simp
      have h5 : pderiv 0 p = C ((pderiv 0 p).coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h0.totalDegree_le)
      rw [h4]
      rw [h5, eval_C] at h3
      simpa using h3.symm
    rw [h2] at h1 hp
    refine ⟨hp, ?_⟩
    have hc : cc (0 + 1) = 0 := cc_one
    rw [hc] at h1
    simpa using h1
  | succ m ih =>
    intro p h b hb
    have hq : TPos (m + 1) (TPos.restr (pderiv 0 p)) := (h.deriv 0).restrict
    have key := ih _ hq (b + ((m : ℝ) + 1) * Real.log ((m + 1) / (m + 2))) (by
      intro y' hy'
      have hw0 : ∀ j, 0 ≤ (Fin.cons 0 y' : Fin (m + 2) → ℝ) j := fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simp
        · simpa using (hy' k).le
      have hw1 : ∃ j, 0 < (Fin.cons 0 y' : Fin (m + 2) → ℝ) j :=
        ⟨Fin.succ 0, by rw [Fin.cons_succ]; exact hy' 0⟩
      have hP := h.pos _ hw0 hw1
      have hQ := (h.deriv 0).pos _ hw0 hw1
      set P := eval (Fin.cons 0 y' : Fin (m + 2) → ℝ) p with hPdef
      set Q := eval (Fin.cons 0 y' : Fin (m + 2) → ℝ) (pderiv 0 p) with hQdef
      set y0 : ℝ := ((m : ℝ) + 2) / (m + 1) * P / Q with hy0
      have hy0p : 0 < y0 := by positivity
      let y : Fin (m + 2) → ℝ := Fin.cons y0 y'
      have hy : ∀ j, 0 < y j := fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa [y] using hy0p
        · simpa [y] using hy' k
      have hyw : (fun j => y j * ww m j) = Fin.cons 0 y' := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [y]
      have hs := step (h.scale hy) (by
        rw [pderiv_scale, map_mul, eval_C, eval_scale, eval_scale, hyw, ← hPdef, ← hQdef]
        have : y 0 = y0 := rfl
        rw [this, hy0]
        field_simp)
      have hr : TPos.restr (pderiv 0 (scale y p)) =
          C y0 * scale y' (TPos.restr (pderiv 0 p)) := by
        rw [pderiv_scale, restr_C_mul, restr_scale]; rfl
      rw [hr, UU_C_mul hy0p.ne', map_mul, eval_C, eval_scale, eval_scale] at hs
      simp only [mul_one] at hs
      have hq' := hq.pos y' (fun i => (hy' i).le) ⟨0, hy' 0⟩
      rw [Real.log_mul hy0p.ne' hq'.ne'] at hs
      have hb' := hb y hy
      rw [Fin.sum_univ_succ] at hb'
      have e1 : Real.log (y 0) = Real.log y0 := rfl
      have e2 : ∑ i : Fin (m + 1), Real.log (y i.succ) = ∑ i, Real.log (y' i) := rfl
      rw [e1, e2] at hb'
      linarith)
    rw [coeff_step] at key
    refine ⟨key.1, le_trans (le_of_eq ?_) key.2⟩
    rw [factorial_log (r := m + 1) (by omega)]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    ring

end BapatGurvitsStability
