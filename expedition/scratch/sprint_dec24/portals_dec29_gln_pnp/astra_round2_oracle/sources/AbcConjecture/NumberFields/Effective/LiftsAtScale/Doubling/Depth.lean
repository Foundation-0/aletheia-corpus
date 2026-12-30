module
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.DoublingStep
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Step
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
theorem _root_.AbcNumberFields.LiftsT.ev_depth (C₁ : ℝ)
    [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊ := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_log_J_le,
    AbcNumberFields.LiftsT.ev_J_ge C₁ (AbcNumberFields.LiftsT.T_self C₁),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hlogJ hC hJ ht
  have hN : 4 * (AbcNumberFields.LiftsT.tt s) ≤ ⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (AbcNumberFields.LiftsT.tt s))]
  have half : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((AbcNumberFields.LiftsT.tt s) + (AbcNumberFields.LiftsT.tt s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 hlogJ
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.AbcNumberFields.LiftsT.ev_ceil {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, 5 ≤ ⌈(AbcNumberFields.LiftsT.tt s) ^ κ⌉₊ ∧ (AbcNumberFields.LiftsT.tt s) ^ κ ≤ ⌈(AbcNumberFields.LiftsT.tt s) ^ κ⌉₊ ∧
    (⌈(AbcNumberFields.LiftsT.tt s) ^ κ⌉₊ : ℝ) ≤ 2 * (AbcNumberFields.LiftsT.tt s) ^ κ := by
  filter_upwards [AbcNumberFields.LiftsT.ev_t 5 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s ht
  have h : 5 ≤ (AbcNumberFields.LiftsT.tt s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (AbcNumberFields.LiftsT.tt s) ^ κ by linarith)]⟩
def _root_.AbcNumberFields.LiftsT.err (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (AbcNumberFields.LiftsT.er s) (κ + 5) + r * ((AbcNumberFields.LiftsT.er s) (κ + 6) + 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k + (AbcNumberFields.LiftsT.er s) (κ + 5))
theorem _root_.AbcNumberFields.LiftsT.ev_err_step {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k r : ℝ, 0 < k → k ≤ 2 * (AbcNumberFields.LiftsT.tt s) ^ κ →
    r ≤ 5 * (AbcNumberFields.LiftsT.tt s) → k * (AbcNumberFields.LiftsT.err s κ k r + (AbcNumberFields.LiftsT.er s) (κ + 6)) ≤ √(wd (AbcNumberFields.LiftsT.eta s)) / (16 * √n * √(AbcNumberFields.LiftsT.tt s)) := by
  filter_upwards [AbcNumberFields.LiftsT.ev_sqrt_wd,
    AbcNumberFields.LiftsT.ev_t ((928 * √n) ^ 2) (AbcNumberFields.LiftsT.T_928 n),
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk hkt hr
  have ht₀ : 0 < (AbcNumberFields.LiftsT.tt s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (AbcNumberFields.LiftsT.tt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (AbcNumberFields.LiftsT.er s) (κ + 5) ≤ 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 :=
    calc k * (AbcNumberFields.LiftsT.er s) (κ + 5) ≤ 2 * (AbcNumberFields.LiftsT.tt s) ^ κ * (AbcNumberFields.LiftsT.er s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((AbcNumberFields.LiftsT.tt s) * (AbcNumberFields.LiftsT.tt s)⁻¹) ^ κ * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 := by rw [AbcNumberFields.LiftsT.er]; ring
      _ = 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (AbcNumberFields.LiftsT.er s) (κ + 6) ≤ 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (AbcNumberFields.LiftsT.er s) (κ + 6) + 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 * √(wd (AbcNumberFields.LiftsT.eta s)) + k * (AbcNumberFields.LiftsT.er s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 4 ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ * (2 * √(wd (AbcNumberFields.LiftsT.eta s))) :=
    calc (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 4 ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (AbcNumberFields.LiftsT.err s κ k r + (AbcNumberFields.LiftsT.er s) (κ + 6)) = k * (AbcNumberFields.LiftsT.er s) (κ + 5) + k * (AbcNumberFields.LiftsT.er s) (κ + 6) +
        r * (k * (AbcNumberFields.LiftsT.er s) (κ + 6) + 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 * √(wd (AbcNumberFields.LiftsT.eta s)) + k * (AbcNumberFields.LiftsT.er s) (κ + 5)) := by
        rw [AbcNumberFields.LiftsT.err, show (AbcNumberFields.LiftsT.eta s) = (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 from rfl]
        generalize (AbcNumberFields.LiftsT.tt s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 + 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 + 5 * (AbcNumberFields.LiftsT.tt s) * (2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 + 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 * √(wd (AbcNumberFields.LiftsT.eta s)) + 2 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 5 + 20 * (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 4 + 10 * ((AbcNumberFields.LiftsT.tt s)⁻¹ * √(wd (AbcNumberFields.LiftsT.eta s))) := by field_simp; ring
    _ ≤ 58 * ((AbcNumberFields.LiftsT.tt s)⁻¹ * √(wd (AbcNumberFields.LiftsT.eta s))) := by linarith
    _ = √(wd (AbcNumberFields.LiftsT.eta s)) / (16 * √n * √(AbcNumberFields.LiftsT.tt s)) * (928 * √n / √(AbcNumberFields.LiftsT.tt s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(AbcNumberFields.LiftsT.tt s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.AbcNumberFields.LiftsT.ev_err_end (a : ℕ) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k r : ℝ, (AbcNumberFields.LiftsT.tt s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (AbcNumberFields.LiftsT.tt s) →
    r * (1 / k) ≤ 1 / 2 ∧ AbcNumberFields.LiftsT.err s (a + 3) k r + r * (1 / k) * √(wd (AbcNumberFields.LiftsT.eta s)) ≤ (AbcNumberFields.LiftsT.er s) a := by
  filter_upwards [AbcNumberFields.LiftsT.ev_sqrt_wd,
    AbcNumberFields.LiftsT.ev_t 4 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 26 0 (a + 2) (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h26 k r hk hr₀ hr
  have ht₀ : 0 < (AbcNumberFields.LiftsT.tt s) := by linarith
  have hu : (AbcNumberFields.LiftsT.tt s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (AbcNumberFields.LiftsT.er s) (a + 3) := by rw [AbcNumberFields.LiftsT.er, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hv := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (AbcNumberFields.LiftsT.tt s) * (AbcNumberFields.LiftsT.er s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (AbcNumberFields.LiftsT.tt s) ^ 2 := by rw [AbcNumberFields.LiftsT.er]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (AbcNumberFields.LiftsT.er s) b ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ * (AbcNumberFields.LiftsT.er s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (AbcNumberFields.LiftsT.eta s) ≤ 1 := pow_le_one₀ (show 0 ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ by positivity) hu
    have h₁ : 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k ≤ 2 * 1 * (AbcNumberFields.LiftsT.tt s)⁻¹ * (AbcNumberFields.LiftsT.er s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h26
    calc AbcNumberFields.LiftsT.err s (a + 3) k r + r * (1 / k) * √(wd (AbcNumberFields.LiftsT.eta s)) ≤ (AbcNumberFields.LiftsT.er s) (a + 3) + 5 * (AbcNumberFields.LiftsT.tt s) * ((AbcNumberFields.LiftsT.tt s)⁻¹ * (AbcNumberFields.LiftsT.er s) (a + 3) +
          2 * 1 * (AbcNumberFields.LiftsT.tt s)⁻¹ * (AbcNumberFields.LiftsT.er s) (a + 3) + (AbcNumberFields.LiftsT.tt s)⁻¹ * (AbcNumberFields.LiftsT.er s) (a + 3)) + 5 * (AbcNumberFields.LiftsT.tt s) * (AbcNumberFields.LiftsT.er s) (a + 3) * (AbcNumberFields.LiftsT.tt s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold AbcNumberFields.LiftsT.err
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (AbcNumberFields.LiftsT.er s) (a + 3) := by field_simp; ring
      _ ≤ (AbcNumberFields.LiftsT.er s) a := h26.trans (anti (by omega))
theorem _root_.AbcNumberFields.LiftsT.ev_heights (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] (hbe0 : c + c' + 6 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm,
    s.lam ^ c + s.lam ^ c' + (AbcNumberFields.LiftsT.slope s) * (n * (s.Del n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (AbcNumberFields.LiftsT.tt s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (AbcNumberFields.LiftsT.slope s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_slope,
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_lam (n * ((n + 4) * C₀ + 22)) 1 (AbcNumberFields.LiftsT.T_nN n C₀) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam 6 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J (4 * n * C₁) 1 (AbcNumberFields.LiftsT.T_4n n C₁) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J 1 (c + c' + 1 + 2 + 1 + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_J_ge 4 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨hΔ₀, hΔ, _⟩ hn h6 hC hM ⟨ht, htl, _⟩ hJ
  clear hbe0
  have hl : 2 ≤ s.lam := ht.trans htl
  rw [pow_one] at hn h6 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.Del n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (AbcNumberFields.LiftsT.slope s) * (n * (s.Del n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [pow_add_pow_le hl c c', pow_add_pow_le hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (AbcNumberFields.LiftsT.slope s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end AbcFoundations.JetTheory.Double
