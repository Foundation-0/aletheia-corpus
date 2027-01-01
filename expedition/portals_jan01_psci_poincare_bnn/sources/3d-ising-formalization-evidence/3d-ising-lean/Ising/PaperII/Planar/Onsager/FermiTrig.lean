import Ising.PaperII.Planar.Onsager.Definitions

set_option autoImplicit false

/-!
# Onsager's formula: the real Fourier modes of the antiperiodic row (stage P2U)

For `θ_p = (2p + 1)π/(2q)` (`p2U_mode`) the `2q` functions `cos(θ_p j)`, `sin(θ_p j)`, `p < q`, of
`j < 2q` are orthogonal with squared length `q`, and complete. `p2U_ferm_shift` is the completeness
relation against the shifted modes: it is the kernel of the antiperiodic shift.
-/

open Finset Matrix

namespace Ising3D

/-- `2 sin x · Σ_{p<q} cos((2p + 1) x) = sin(2q x)`. -/
theorem p2U_ferm_cos_telescope (x : ℝ) (q : ℕ) :
    2 * Real.sin x * ∑ p ∈ Finset.range q, Real.cos ((2 * (p : ℝ) + 1) * x) =
      Real.sin (2 * q * x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : Real.sin (2 * ((q + 1 : ℕ) : ℝ) * x) =
        Real.sin ((2 * (q : ℝ) + 1) * x + x) := by push_cast; ring_nf
    have h2 : Real.sin (2 * (q : ℝ) * x) = Real.sin ((2 * (q : ℝ) + 1) * x - x) := by ring_nf
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- `Σ_{p<q} cos(θ_p m) = q δ_{m,0}` for integers `|m| < 2q`. -/
theorem p2U_ferm_cos_sum (q : ℕ) (m : ℤ) (hm : |m| < 2 * q) :
    ∑ p : Fin q, Real.cos (p2U_mode q p * m) = if m = 0 then (q : ℝ) else 0 := by
  by_cases h0 : m = 0
  · subst h0
    simp
  · simp only [h0, ↓reduceIte]
    have hq : (0 : ℝ) < q := by
      have h1 := abs_nonneg m
      have h2 : (0 : ℤ) < q := by omega
      exact_mod_cast h2
    have hx : ∀ p : Fin q, p2U_mode q p * m =
        (2 * ((p : ℕ) : ℝ) + 1) * (Real.pi * m / (2 * q)) := by
      intro p; rw [p2U_mode]; ring
    simp only [hx]
    rw [Fin.sum_univ_eq_sum_range
      (fun p : ℕ ↦ Real.cos ((2 * (p : ℝ) + 1) * (Real.pi * m / (2 * q)))) q]
    have ht := p2U_ferm_cos_telescope (Real.pi * m / (2 * q)) q
    have hs : Real.sin (2 * q * (Real.pi * m / (2 * q))) = 0 := by
      have : 2 * (q : ℝ) * (Real.pi * m / (2 * q)) = m * Real.pi := by field_simp
      rw [this, Real.sin_int_mul_pi]
    rw [hs] at ht
    have hne : Real.sin (Real.pi * m / (2 * q)) ≠ 0 := by
      intro h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
      have hk2 : (m : ℝ) = 2 * q * k := by
        have hpi := Real.pi_ne_zero
        field_simp at hk
        linarith
      have hk3 : m = 2 * q * k := by exact_mod_cast hk2
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk3; exact h0 hk3
      have h1 : 1 ≤ |k| := Int.one_le_abs hk0
      rw [hk3, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * q)] at hm
      nlinarith [abs_nonneg k]
    rcases mul_eq_zero.1 ht with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · norm_num at h'
      · exact absurd h' hne
    · exact h

/-- `cos(2q θ_p) = -1`: the modes are antiperiodic. -/
theorem p2U_ferm_cos_period (q : ℕ) (p : Fin q) : Real.cos (p2U_mode q p * (2 * q)) = -1 := by
  have hq : (q : ℝ) ≠ 0 := by
    have := p.isLt
    exact_mod_cast (by omega : (q : ℕ) ≠ 0)
  have h : p2U_mode q p * (2 * q) = Real.pi + ((p : ℕ) : ℤ) * (2 * Real.pi) := by
    rw [p2U_mode]
    push_cast
    field_simp
    ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi]

/-- The real Fourier modes: `inl p ↦ cos(θ_p j)`, `inr p ↦ sin(θ_p j)`. -/
noncomputable def p2U_ferm_u (q : ℕ) (a : Fin q ⊕ Fin q) (j : Fin (2 * q)) : ℂ :=
  Sum.elim (fun p ↦ (Real.cos (p2U_mode q p * (j : ℕ)) : ℂ))
    (fun p ↦ (Real.sin (p2U_mode q p * (j : ℕ)) : ℂ)) a

/-- The modes shifted by one site: `cos(θ_p (j - 1))`, `sin(θ_p (j - 1))`. -/
noncomputable def p2U_ferm_w (q : ℕ) (a : Fin q ⊕ Fin q) (j : Fin (2 * q)) : ℂ :=
  Sum.elim (fun p ↦ (Real.cos (p2U_mode q p * ((j : ℕ) - 1)) : ℂ))
    (fun p ↦ (Real.sin (p2U_mode q p * ((j : ℕ) - 1)) : ℂ)) a

/-- Completeness: `Σ_p (cos(θ_p j) cos(θ_p k) + sin(θ_p j) sin(θ_p k)) = q δ_{jk}`. -/
theorem p2U_ferm_complete (q : ℕ) (j k : Fin (2 * q)) :
    ∑ a, p2U_ferm_u q a j * p2U_ferm_u q a k = if j = k then (q : ℂ) else 0 := by
  have h := p2U_ferm_cos_sum q ((j : ℕ) - (k : ℕ) : ℤ) (by
    have := j.isLt; have := k.isLt; rw [abs_lt]; constructor <;> omega)
  have h2 : ∑ p : Fin q, (Real.cos (p2U_mode q p * (j : ℕ)) * Real.cos (p2U_mode q p * (k : ℕ)) +
      Real.sin (p2U_mode q p * (j : ℕ)) * Real.sin (p2U_mode q p * (k : ℕ))) =
      if j = k then (q : ℝ) else 0 := by
    have hjk : ((j : ℕ) - (k : ℕ) : ℤ) = 0 ↔ j = k := by rw [Fin.ext_iff]; omega
    rw [← if_congr hjk rfl rfl, ← h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Real.cos_sub]
    push_cast
    ring_nf
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [p2U_ferm_u, Sum.elim_inl, Sum.elim_inr]
  have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) h2
  simp only [apply_ite (fun x : ℝ ↦ (x : ℂ))] at h3
  push_cast at h3 ⊢
  exact h3

/-- Orthogonality: `Σ_j u_a(j) u_b(j) = q δ_{ab}` for the `2q` real modes. It follows from
completeness because the matrix of the modes is square. -/
theorem p2U_ferm_orth (q : ℕ) (hq : q ≠ 0) (a b : Fin q ⊕ Fin q) :
    ∑ j, p2U_ferm_u q a j * p2U_ferm_u q b j = if a = b then (q : ℂ) else 0 := by
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  let U : Matrix (Fin (2 * q)) (Fin q ⊕ Fin q) ℂ := Matrix.of fun j a ↦ p2U_ferm_u q a j
  have h1 : U * ((q : ℂ)⁻¹ • Uᵀ) = 1 := by
    ext j k
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [U, Matrix.of_apply, Matrix.transpose_apply]
    rw [p2U_ferm_complete, Matrix.one_apply]
    split_ifs <;> simp [hqc]
  let e : Fin (2 * q) ≃ Fin q ⊕ Fin q := (finCongr (two_mul q)).trans finSumFinEquiv.symm
  have h2 := (Matrix.mul_eq_one_comm_of_equiv e).1 h1
  have h3 := congrFun (congrFun h2 a) b
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul] at h3
  simp only [U, Matrix.of_apply, Matrix.transpose_apply] at h3
  rw [inv_mul_eq_iff_eq_mul₀ hqc] at h3
  rw [h3]
  split_ifs <;> simp

/-- The kernel of the antiperiodic shift: `Σ_a u_a(j) u_a(k - 1)` is `q` for `k = j + 1`, `-q` for
`j = 2q - 1`, `k = 0`, and `0` otherwise. -/
theorem p2U_ferm_shift (q : ℕ) (j k : Fin (2 * q)) :
    ∑ a, p2U_ferm_u q a j * p2U_ferm_w q a k =
      if (j : ℕ) + 1 = k then (q : ℂ) else if (j : ℕ) + 1 = 2 * q ∧ (k : ℕ) = 0 then -q else 0 := by
  have h2 : ∑ p : Fin q, (Real.cos (p2U_mode q p * (j : ℕ)) *
      Real.cos (p2U_mode q p * ((k : ℕ) - 1)) +
      Real.sin (p2U_mode q p * (j : ℕ)) * Real.sin (p2U_mode q p * ((k : ℕ) - 1))) =
      if (j : ℕ) + 1 = k then (q : ℝ) else if (j : ℕ) + 1 = 2 * q ∧ (k : ℕ) = 0 then -q else 0 := by
    have e : ∀ p : Fin q, Real.cos (p2U_mode q p * (j : ℕ)) *
        Real.cos (p2U_mode q p * ((k : ℕ) - 1)) +
        Real.sin (p2U_mode q p * (j : ℕ)) * Real.sin (p2U_mode q p * ((k : ℕ) - 1)) =
        Real.cos (p2U_mode q p * (((j : ℕ) + 1 - (k : ℕ) : ℤ) : ℝ)) := by
      intro p
      rw [← Real.cos_sub]
      push_cast
      ring_nf
    simp only [e]
    by_cases hw : (j : ℕ) + 1 = 2 * q ∧ (k : ℕ) = 0
    · simp only [hw, ↓reduceIte, and_self]
      have h3 : (((j : ℕ) + 1 - (k : ℕ) : ℤ) : ℝ) = 2 * q := by
        have : ((j : ℕ) + 1 - (k : ℕ) : ℤ) = 2 * q := by omega
        rw [this]; push_cast; ring
      simp only [hw.2] at h3 ⊢
      simp only [h3, p2U_ferm_cos_period]
      simp
    · simp only [hw, ↓reduceIte]
      rw [p2U_ferm_cos_sum q _ (by
        have := j.isLt; have := k.isLt; rw [abs_lt]; constructor <;> omega)]
      exact if_congr (by omega) rfl rfl
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [p2U_ferm_u, p2U_ferm_w, Sum.elim_inl, Sum.elim_inr]
  have h3 := congrArg (fun x : ℝ ↦ (x : ℂ)) h2
  simp only [apply_ite (fun x : ℝ ↦ (x : ℂ))] at h3
  push_cast at h3 ⊢
  exact h3

/-- The shifted cosine mode: `cos(θ(j - 1)) = cos θ cos(θ j) + sin θ sin(θ j)`. -/
theorem p2U_ferm_w_inl (q : ℕ) (p : Fin q) (j : Fin (2 * q)) :
    p2U_ferm_w q (Sum.inl p) j = (Real.cos (p2U_mode q p) : ℂ) * p2U_ferm_u q (Sum.inl p) j +
      (Real.sin (p2U_mode q p) : ℂ) * p2U_ferm_u q (Sum.inr p) j := by
  simp only [p2U_ferm_u, p2U_ferm_w, Sum.elim_inl, Sum.elim_inr]
  rw [mul_sub, mul_one, Real.cos_sub]
  push_cast
  ring

/-- The shifted sine mode: `sin(θ(j - 1)) = cos θ sin(θ j) - sin θ cos(θ j)`. -/
theorem p2U_ferm_w_inr (q : ℕ) (p : Fin q) (j : Fin (2 * q)) :
    p2U_ferm_w q (Sum.inr p) j = (Real.cos (p2U_mode q p) : ℂ) * p2U_ferm_u q (Sum.inr p) j -
      (Real.sin (p2U_mode q p) : ℂ) * p2U_ferm_u q (Sum.inl p) j := by
  simp only [p2U_ferm_u, p2U_ferm_w, Sum.elim_inl, Sum.elim_inr]
  rw [mul_sub, mul_one, Real.sin_sub]
  push_cast
  ring

end Ising3D
