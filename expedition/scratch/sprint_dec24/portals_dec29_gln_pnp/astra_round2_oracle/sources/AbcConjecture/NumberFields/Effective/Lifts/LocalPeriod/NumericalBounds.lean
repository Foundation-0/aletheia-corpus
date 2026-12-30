module
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Cone
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
theorem _root_.AbcNumberFields.Lifts.ev_kap (c : ℕ)
    (hbe0 : 4 * c + 1 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, s.lam ^ c * kap s ≤ s.ti c := by
  filter_upwards [AbcNumberFields.Lifts.ev_fano c (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s h h0
  clear hbe0
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.AbcNumberFields.Lifts.ev_num (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ p : PrimeWindow₂ C₀ s.J, Num s n C₀ p.1 := by
  filter_upwards [AbcNumberFields.Lifts.ev_J_ge 10 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_t (n + 1) (AbcNumberFields.Lifts.T_n1 n),
    AbcNumberFields.Lifts.ev_lam 1 2 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_kap 3 (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_lam_ge 16 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_Del n (by omega : 1 ≤ C₀),
    AbcNumberFields.Lifts.ev_lam ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (AbcNumberFields.Lifts.T_52N n C₀) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_t ((n + 4) * C₀ + 21) (AbcNumberFields.Lifts.T_N n C₀)]
    with s hJ ⟨ht, htl, hlJ⟩ hn hsq hκ h16 ⟨_, hDel, hbase⟩ hlog hc p
  set b : ℝ := (s.base n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hJ5 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hJ5.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hsz : ∀ k, (s.sz n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.sz, hb]
  have hbk : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJ, ht, hn, htl, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.ti 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * kap s ≤ s.lam * s.lam ^ 2 * kap s := by gcongr; exact kap_nonneg s
      _ = s.lam ^ 3 * kap s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.sz n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hsz]; positivity) (by rw [hsz, pow_succ]; nlinarith [hbk k])
      _ = (k + 1) * s.Del n C₀ := by rw [Real.log_pow, Sc.Del]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.Del n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [hsz, hsz, pow_succ b]
    nlinarith [hbk k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbk k))]
  · rw [hsz, pow_succ b]
    nlinarith [hbk k]
namespace Num
variable {s : Sc} {n C₀ p : ℕ} (h : Num s n C₀ p)
include h
end Num
end AbcFoundations.JetTheory.LocalPeriod
