module
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Cone
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.CutAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
structure _root_.AbcNumberFields.LiftsT.Num (s : Sc) (n C₀ p : ℕ) : Prop where
  J_ge : 10 ≤ s.J
  t_ge : 2 ≤ (AbcNumberFields.LiftsT.tt s)
  n_le : (n : ℝ) + 1 ≤ (AbcNumberFields.LiftsT.tt s)
  lam_ge : (AbcNumberFields.LiftsT.tt s) ≤ s.lam
  sq_le : (AbcNumberFields.LiftsT.tt s) ^ 2 ≤ s.J
  kap_le : 16 * s.lam ^ 2 * kap s ≤ 1
  log_sz : ∀ k ≤ 2 * n + 51, Real.log (s.sz n C₀ k) ≤ s.J
  log_P : Real.log (p ^ n : ℕ) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2
  ratio : ∀ k, 2 * (s.sz n C₀ k : ℝ) * s.J ^ 5 ≤ s.sz n C₀ (k + 1)
  P_le : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.sz n C₀ (k + 1)
  p_ge : 1 ≤ p
theorem _root_.AbcNumberFields.LiftsT.ev_kap (c : ℕ)
    (hbe0 : 4 * c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, s.lam ^ c * kap s ≤ s.ti c := by
  filter_upwards [AbcNumberFields.LiftsT.ev_fano c (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s h h0
  clear hbe0
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.AbcNumberFields.LiftsT.ev_num (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ p : PrimeWindow₂ C₀ s.J, AbcNumberFields.LiftsT.Num s n C₀ p.1 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_J_ge 10 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_t (n + 1) (AbcNumberFields.LiftsT.T_n1 n),
    AbcNumberFields.LiftsT.ev_lam 1 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_kap 3 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 16 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_Del n (by omega : 1 ≤ C₀),
    AbcNumberFields.LiftsT.ev_lam ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (AbcNumberFields.LiftsT.T_52N n C₀) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_t ((n + 4) * C₀ + 21) (AbcNumberFields.LiftsT.T_N n C₀)]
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
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (AbcNumberFields.LiftsT.tt s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.Del n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by nlinarith
  · rw [hsz, hsz, pow_succ b]
    nlinarith [hbk k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbk k))]
  · rw [hsz, pow_succ b]
    nlinarith [hbk k]
namespace Num
variable {s : Sc} {n C₀ p : ℕ} (h : AbcNumberFields.LiftsT.Num s n C₀ p)
include h
theorem _root_.AbcNumberFields.LiftsT.Num.two_le_J : 2 ≤ s.J := by linarith [h.J_ge]
theorem _root_.AbcNumberFields.LiftsT.Num.lam_pos : 0 < s.lam := by linarith [h.t_ge, h.lam_ge]
theorem _root_.AbcNumberFields.LiftsT.Num.coe_lN_eq_lam : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ h.lam_pos.le
theorem _root_.AbcNumberFields.LiftsT.Num.eta_mem : 0 ≤ (AbcNumberFields.LiftsT.eta s) ∧ (AbcNumberFields.LiftsT.eta s) ≤ 1 := by
  have ht : 2 ≤ (AbcNumberFields.LiftsT.tt s) := h.t_ge
  exact ⟨by unfold AbcNumberFields.LiftsT.eta; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem _root_.AbcNumberFields.LiftsT.Num.hi_mem : s.lam ≤ hiN (AbcNumberFields.LiftsT.eta s) s.lam ∧ (hiN (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.eta_mem
  have := h.lam_pos
  rw [hiN, Real.coe_toNNReal _ (by unfold hi; positivity), hi]
  constructor <;> nlinarith
theorem _root_.AbcNumberFields.LiftsT.Num.wd_le : wd (AbcNumberFields.LiftsT.eta s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.eta_mem
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem _root_.AbcNumberFields.LiftsT.Num.one_le_rho (r : ℕ) : 1 ≤ (AbcNumberFields.LiftsT.rho s) r ∧ ((AbcNumberFields.LiftsT.rho s) r : ℝ) = (AbcNumberFields.LiftsT.tt s) ^ r := by
  have : 1 ≤ (AbcNumberFields.LiftsT.tt s) ^ r := one_le_pow₀ (by linarith [h.t_ge])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem _root_.AbcNumberFields.LiftsT.Num.kap_weight {ϱ : ℝ} (hϱ : ϱ ≤ 2 * s.lam) : 4 * ϱ * kap s ≤ 1 := by
  have := kap_nonneg s
  have h1 : 1 ≤ s.lam := by linarith [h.t_ge, h.lam_ge]
  have : ϱ * kap s ≤ 2 * s.lam ^ 2 * kap s := by gcongr; nlinarith
  nlinarith [h.kap_le, mul_nonneg (sq_nonneg s.lam) (kap_nonneg s)]
theorem _root_.AbcNumberFields.LiftsT.Num.log_card_P [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_P.trans h.sq_le
theorem _root_.AbcNumberFields.LiftsT.Num.log_card_sz {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.sz n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_sz k hk
theorem _root_.AbcNumberFields.LiftsT.Num.div_le {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.J_ge]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem _root_.AbcNumberFields.LiftsT.Num.share (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJ : 0 < s.J := by linarith [h.J_ge]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJ]; exact h.J_ge)
theorem _root_.AbcNumberFields.LiftsT.Num.pow_le_P : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.p_ge) (by omega)
theorem _root_.AbcNumberFields.LiftsT.Num.P_le_sz (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.sz n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.J_ge]))).trans (h.P_le k)
theorem _root_.AbcNumberFields.LiftsT.Num.P_div_sz (k : ℕ) : (p : ℝ) ^ n / s.sz n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.div_le (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.P_le k))
  have := h.pow_le_P
  have : 0 < s.J := by linarith [h.J_ge]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end Num
end AbcFoundations.JetTheory.LocalPeriod
