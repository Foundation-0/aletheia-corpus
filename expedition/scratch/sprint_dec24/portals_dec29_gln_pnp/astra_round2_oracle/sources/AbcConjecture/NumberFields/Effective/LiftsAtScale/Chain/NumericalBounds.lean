module
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
structure _root_.AbcNumberFields.LiftsT.Large (s : Sc) : Prop where
  t : 100 ≤ (AbcNumberFields.LiftsT.tt s)
  lam : 100 * (AbcNumberFields.LiftsT.tt s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.AbcNumberFields.LiftsT.ev_large : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, AbcNumberFields.LiftsT.Large s := by
  filter_upwards [AbcNumberFields.LiftsT.ev_t 100 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 100 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace Large
variable {s : Sc} (h : AbcNumberFields.LiftsT.Large s)
include h
theorem _root_.AbcNumberFields.LiftsT.Large.t_pos : 0 < (AbcNumberFields.LiftsT.tt s) := by linarith [h.t]
theorem _root_.AbcNumberFields.LiftsT.Large.t_le_sq : 100 * (AbcNumberFields.LiftsT.tt s) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by nlinarith [h.t]
theorem _root_.AbcNumberFields.LiftsT.Large.big : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.t_le_sq]
theorem _root_.AbcNumberFields.LiftsT.Large.one_le : 1 ≤ s.lam := by linarith [h.big]
theorem _root_.AbcNumberFields.LiftsT.Large.lam_pos : 0 < s.lam := by linarith [h.big]
theorem _root_.AbcNumberFields.LiftsT.Large.scaleError_pos (a : ℕ) : 0 < (AbcNumberFields.LiftsT.er s) a := pow_pos (inv_pos.2 h.t_pos) a
theorem _root_.AbcNumberFields.LiftsT.Large.invPowT_pos (c : ℕ) : 0 < s.ti c := pow_pos (inv_pos.2 h.lam_pos) c
theorem _root_.AbcNumberFields.LiftsT.Large.er_le_er_of_le {a b : ℕ} (hab : a ≤ b) : (AbcNumberFields.LiftsT.er s) b ≤ (AbcNumberFields.LiftsT.er s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.t_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.AbcNumberFields.LiftsT.Large.ti_le_ti_of_le {a b : ℕ} (hab : a ≤ b) : s.ti b ≤ s.ti a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lam_pos).le (inv_le_one_of_one_le₀ h.one_le) hab
theorem _root_.AbcNumberFields.LiftsT.Large.invPowT_le_one (c : ℕ) : s.ti c ≤ 1 := h.ti_le_ti_of_le (Nat.zero_le c)
theorem _root_.AbcNumberFields.LiftsT.Large.lam_mul_ti_one : s.lam * s.ti 1 = 1 := by rw [Sc.ti, pow_one, mul_inv_cancel₀ h.lam_pos.ne']
theorem _root_.AbcNumberFields.LiftsT.Large.pow_mul_er_add (r a : ℕ) : (AbcNumberFields.LiftsT.tt s) ^ r * (AbcNumberFields.LiftsT.er s) (a + r) = (AbcNumberFields.LiftsT.er s) a := by
  rw [AbcNumberFields.LiftsT.er, AbcNumberFields.LiftsT.er, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.t_pos.ne', one_pow, mul_one]
theorem _root_.AbcNumberFields.LiftsT.Large.hundred_mul_er_succ_le (a : ℕ) : 100 * (AbcNumberFields.LiftsT.er s) (a + 1) ≤ (AbcNumberFields.LiftsT.er s) a := by
  rw [← h.pow_mul_er_add 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.scaleError_pos _).le
theorem _root_.AbcNumberFields.LiftsT.Large.hundred_mul_er_le_er_of_lt {a b : ℕ} (hab : a < b) : 100 * (AbcNumberFields.LiftsT.er s) b ≤ (AbcNumberFields.LiftsT.er s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.er_le_er_of_le hab) (by norm_num)) (h.hundred_mul_er_succ_le a)
theorem _root_.AbcNumberFields.LiftsT.Large.hundred_mul_er_le_one {a : ℕ} (ha : 0 < a) : 100 * (AbcNumberFields.LiftsT.er s) a ≤ 1 := h.hundred_mul_er_le_er_of_lt ha
theorem _root_.AbcNumberFields.LiftsT.Large.pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le hab
theorem _root_.AbcNumberFields.LiftsT.Large.pow_lt {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.big (pow_pos h.lam_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le hab
theorem _root_.AbcNumberFields.LiftsT.Large.one_le_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le
theorem _root_.AbcNumberFields.LiftsT.Large.pow_add_le {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.pow_lt ha, h.pow_lt hb, h.one_le_pow m]
theorem _root_.AbcNumberFields.LiftsT.Large.lam_t_sq : 100 * (s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lam_pos]
theorem _root_.AbcNumberFields.LiftsT.Large.J_le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le.trans h.J) three_ne_zero
theorem _root_.AbcNumberFields.LiftsT.Large.J_le_two_sq : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le]
end Large
theorem _root_.AbcNumberFields.LiftsT.ev_log_size (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ k ≤ m,
    400 * Real.log (s.base n C₀ ^ k + 2 : ℕ) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_Del n h,
    AbcNumberFields.LiftsT.ev_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (AbcNumberFields.LiftsT.linear_succ_logSize_le_T n C₀ hm),
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.base n C₀ := by
    have := Real.log_le_self (x := s.base n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.Del at this
    linarith
  have hpow : (1 : ℝ) ≤ s.base n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.base n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base n C₀ ^ (m + 1) :=
    calc ((s.base n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base n C₀ * s.base n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.base n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
  calc 400 * Real.log (s.base n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.Del n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.Del
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (AbcNumberFields.LiftsT.tt s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (AbcNumberFields.LiftsT.tt s) := by ring
    _ ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by rw [sq]; gcongr
theorem _root_.AbcNumberFields.LiftsT.ev_base_Chain (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, 1 ≤ s.base n C₀ := by
  filter_upwards [AbcNumberFields.LiftsT.ev_Del n h,
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.Del, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end AbcFoundations.JetTheory.Chain
