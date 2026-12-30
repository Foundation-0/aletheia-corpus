import AbcConjecture.NumberFields.AllDegrees.SingleScale.Scale

noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Ctx.Nums
open AbcFoundations

variable {A : Host} {n : ℕ} {K : Ctx A n} (h : K.Nums)
include h

theorem Q_ge' : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.Q_ge
theorem one_le_Q : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.Q_ge'
theorem Q_pos : (0 : ℝ) < K.Q := one_pos.trans_le h.one_le_Q
theorem n_le' : (n : ℝ) ≤ K.Q := by exact_mod_cast h.n_le
theorem pow_pos' (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.Q_pos i
theorem one_le_pow (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.one_le_Q
theorem pow_le_pow {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.one_le_Q hij
theorem mul_pow_le {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.Q_ge' (h.pow_pos' i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.pow_le_pow hij
theorem nat_mul_pow_le {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.mul_pow_le hij
theorem nat_one_le_pow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.one_le_pow i
theorem one_le_J : 1 ≤ K.J := (h.one_le_pow 60).trans h.J_ge
theorem J_pos : 0 < K.J := one_pos.trans_le h.one_le_J
theorem one_le_lam : 1 ≤ K.lam := (h.one_le_pow 60).trans h.lam_ge
theorem lam_pos : 0 < K.lam := one_pos.trans_le h.one_le_lam
theorem mul_div_le {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.pow_pos' j) (h.pow_pos' i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.mul_pow_le hij) hx
theorem pow_mul_div (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.pow_pos' a).ne'
  have h₂ := (h.pow_pos' i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem scaleUnit_eq_div_pow (i : ℕ) : K.er i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem scaleUnit_zero : K.er 0 = K.lam := by rw [scaleUnit_eq_div_pow, pow_zero, div_one]
theorem scaleUnit_pos (i : ℕ) : 0 < K.er i := div_pos h.lam_pos (h.pow_pos' i)
theorem scaleUnit_le_scaleUnit_of_le {i j : ℕ} (hij : i ≤ j) : K.er j ≤ K.er i :=
  div_le_div_of_nonneg_left h.lam_pos.le (h.pow_pos' i) (h.pow_le_pow hij)
theorem hundred_mul_scaleUnit_le {i j : ℕ} (hij : i < j) : 100 * K.er j ≤ K.er i := h.mul_div_le h.lam_pos.le hij
theorem pow_mul_scaleUnit {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.er j = K.er i := h.pow_mul_div _ e
theorem base_mul_scaleUnit_succ (i : ℕ) : K.Q * K.er (i + 1) = K.er i := by simpa using h.pow_mul_scaleUnit (a := 1) (i := i) rfl
omit h in
theorem scaleUnit_mul_scaleUnit (i j : ℕ) : K.er i * K.er j = K.er (i + j) * K.lam := by
  simp only [scaleUnit_eq_div_pow, pow_add]
  ring
theorem one_le_scaleUnit {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.er i :=
  le_trans ((one_le_div (h.pow_pos' 60)).2 h.lam_ge) (h.scaleUnit_le_scaleUnit_of_le hi)
theorem L_pos : 0 < K.L := div_pos h.J_pos (h.pow_pos' 13)
theorem pow_mul_L : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.pow_pos' 13).ne'
omit h in
theorem mul_scaleUnit_eq_scaleUnit_add_thirteen_mul (i : ℕ) : K.L * K.er i = K.er (i + 13) * K.J := by
  simp only [scaleUnit_eq_div_pow, Ctx.L, pow_add]
  ring
theorem tr_le_one : K.S.tr ≤ 1 := h.tr.1.trans ((div_le_one (h.pow_pos' 60)).2 (h.one_le_pow 60))
theorem eta_le_one : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.pow_pos' 60)).2 (h.one_le_pow 60))
theorem D₀_pos : 0 < K.D₀ := h.J_pos.trans_le h.low.2.2.1
theorem lost_le_mu : K.S.lost ≤ K.μ := (le_mul_of_one_le_left h.lost.1 (h.one_le_pow 20)).trans h.lost.2.1
theorem mu_nonneg : 0 ≤ K.μ := h.lost.1.trans h.lost_le_mu
theorem pow_mul_D₀_le : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.D₀_pos.le (h.one_le_lam.trans h.low.2.2.2)) (h.pow_pos' 20).le).trans
    h.lost.2.2
theorem pow_mul_J_le_mu : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.pow_pos' 20).le).trans h.pow_mul_D₀_le).trans
    (mul_le_of_le_one_left h.mu_nonneg h.eta_le_one)
theorem one_le_mu : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.one_le_pow 20) h.one_le_J).trans h.pow_mul_J_le_mu
theorem lt_card {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.room
theorem one_le_rho : 1 ≤ K.ρ := by exact_mod_cast h.one_le_lam.trans h.low.2.2.2
omit h in
theorem sig_sq : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.κ_nonneg
theorem sig_bounds : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lam_pos
  obtain ⟨h₁, h₂⟩ := h.kap
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sig_pos : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lam_pos]) h.sig_bounds.1
theorem n_mul_kap_le : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.n_le' h.kap.2 K.S.κ_nonneg h.Q_pos.le
    _ = _ := by ring
theorem ceil_scaleUnit_four_bounds : K.er 4 ≤ (⌈K.er 4⌉₊ : ℝ) ∧ (⌈K.er 4⌉₊ : ℝ) ≤ 2 * K.er 4 ∧ 0 < ⌈K.er 4⌉₊ ∧ ⌈K.er 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.scaleUnit_pos 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.scaleUnit_pos 4).le, h.one_le_scaleUnit (i := 4) (by norm_num)]
  · exact ((h.scaleUnit_le_scaleUnit_of_le (Nat.zero_le 4)).trans_eq scaleUnit_zero).trans h.low.2.2.2

end AbcNumberFields.DegreeFree.Layer.Ctx.Nums
