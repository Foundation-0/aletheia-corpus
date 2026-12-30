module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.DoublingStep
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Doubling.Basic
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
theorem _root_.AbcNumberFields.Lifts.ev_depth (C₁ : ℝ)
    [AbcNumberFields.Lifts.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [AbcNumberFields.Lifts.ev_J_ge C₁ (AbcNumberFields.Lifts.T_self C₁),
    AbcNumberFields.Lifts.ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hC hJ ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have half : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.AbcNumberFields.Lifts.ev_ceil {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [AbcNumberFields.Lifts.ev_t 5 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
theorem _root_.AbcNumberFields.Lifts.ev_err_step {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (err s κ k r + s.er (κ + 6)) ≤ √(wd s.eta) / (16 * √n * √s.t) := by
  filter_upwards [AbcNumberFields.Lifts.ev_sqrt_wd,
    AbcNumberFields.Lifts.ev_t ((928 * √n) ^ 2) (AbcNumberFields.Lifts.T_928 n),
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk hkt hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.er (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.er (κ + 5) ≤ 2 * s.t ^ κ * s.er (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.er]; ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * s.er (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.er (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(wd s.eta) + k * s.er (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(wd s.eta)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (err s κ k r + s.er (κ + 6)) = k * s.er (κ + 5) + k * s.er (κ + 6) +
        r * (k * s.er (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(wd s.eta) + k * s.er (κ + 5)) := by
        rw [err, show s.eta = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(wd s.eta) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(wd s.eta)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(wd s.eta)) := by linarith
    _ = √(wd s.eta) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.AbcNumberFields.Lifts.ev_err_end (a : ℕ) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ err s (a + 3) k r + r * (1 / k) * √(wd s.eta) ≤ s.er a := by
  filter_upwards [AbcNumberFields.Lifts.ev_sqrt_wd,
    AbcNumberFields.Lifts.ev_t 4 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.eventually_mul_pow_mul_er_le 26 0 (a + 2) (AbcNumberFields.Lifts.T_num (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h26 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.er (a + 3) := by rw [Sc.er, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hv := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.er 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.er]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.er b ≤ s.t⁻¹ * s.er (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.eta ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.eta * √(wd s.eta) / k ≤ 2 * 1 * s.t⁻¹ * s.er (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h26
    calc err s (a + 3) k r + r * (1 / k) * √(wd s.eta) ≤ s.er (a + 3) + 5 * s.t * (s.t⁻¹ * s.er (a + 3) +
          2 * 1 * s.t⁻¹ * s.er (a + 3) + s.t⁻¹ * s.er (a + 3)) + 5 * s.t * s.er (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold err
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.er (a + 3) := by field_simp; ring
      _ ≤ s.er a := h26.trans (anti (by omega))
theorem _root_.AbcNumberFields.Lifts.ev_heights (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C₁ : ℝ)] (hbe0 : c + c' + 6 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm,
    s.lam ^ c + s.lam ^ c' + s.slope * (n * (s.Del n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.slope * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_slope,
    AbcNumberFields.Lifts.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.ev_lam (n * ((n + 4) * C₀ + 22)) 1 (AbcNumberFields.Lifts.T_nN n C₀) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_lam 6 1 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J (4 * n * C₁) 1 (AbcNumberFields.Lifts.T_4n n C₁) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J 1 (c + c' + 1 + 2 + 1 + 1) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_J_ge 4 (AbcNumberFields.Lifts.T_num (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨hΔ₀, hΔ, _⟩ hn h6 hC hM ⟨ht, htl, _⟩ hJ
  clear hbe0
  have hl : 2 ≤ s.lam := ht.trans htl
  rw [pow_one] at hn h6 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.Del n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.slope * (n * (s.Del n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [pow_add_pow_le hl c c', pow_add_pow_le hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.slope * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end AbcFoundations.JetTheory.Double
