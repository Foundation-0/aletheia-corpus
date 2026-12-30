module
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
theorem _root_.AbcNumberFields.Lifts.ev_large : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, Large s := by
  filter_upwards [AbcNumberFields.Lifts.ev_t 100 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam 100 2 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace Large
variable {s : Sc} (h : Large s)
include h
end Large
theorem _root_.AbcNumberFields.Lifts.ev_log_size (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ k ≤ m,
    400 * Real.log (s.base n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [AbcNumberFields.Lifts.ev_Del n h,
    AbcNumberFields.Lifts.ev_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (AbcNumberFields.Lifts.linear_succ_logSize_le_T n C₀ hm),
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hD ht h1 k hk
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
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.AbcNumberFields.Lifts.ev_base_Chain (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, 1 ≤ s.base n C₀ := by
  filter_upwards [AbcNumberFields.Lifts.ev_Del n h,
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.Del, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end AbcFoundations.JetTheory.Chain
