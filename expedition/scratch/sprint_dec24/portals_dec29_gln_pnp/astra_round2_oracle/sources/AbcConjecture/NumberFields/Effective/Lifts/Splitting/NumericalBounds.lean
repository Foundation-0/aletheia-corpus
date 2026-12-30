module
public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.SizesAtPrime

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
theorem _root_.AbcNumberFields.Lifts.ev_window : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, wd s.eta ≤ 1 / 100 ∧ (hiN s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [AbcNumberFields.Lifts.ev_t 10 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ht hl
  have h₀ : 0 ≤ s.eta := sq_nonneg _
  have h₁ : s.eta ≤ 1 / 100 :=
    calc s.eta ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(wd_le h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hi; positivity), hi]
  nlinarith
theorem _root_.AbcNumberFields.Lifts.ev_spread {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ p : PrimeWindow₂ C₀ s.J,
    Spread (succNode (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.nS C₀)) s.J⁻¹ := by
  filter_upwards [AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hJ p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (sq_le_prime h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.nS C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.nS C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.nS C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.nS C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.nS C₀ + 1 : ℕ) / (2 * s.J) + (s.nS C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast card_node_le _ _ _ c) card
theorem _root_.AbcNumberFields.Lifts.ev_log_sz (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ k' ≤ k,
    100 * Real.log (s.sz n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [AbcNumberFields.Lifts.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.ev_t (100 * (k * ((n + 4) * C₀ + 21) + 2)) (AbcNumberFields.Lifts.linear_logSize_le_T n C₀ hm),
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hJ k' hk
  have base : (1 : ℝ) ≤ s.base n C₀ := (one_le_pow₀ hJ).trans (Nat.le_ceil _)
  have hpow : (1 : ℝ) ≤ (s.base n C₀ : ℝ) ^ k := one_le_pow₀ base
  have log3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.sz n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.sz n C₀ k') ≤ Real.log (3 * (s.base n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.sz]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.Del n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.Del]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.AbcNumberFields.Lifts.ev_log_pow (n C₀ : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ p : PrimeWindow₂ C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [AbcNumberFields.Lifts.ev_lam (n * (C₀ + 1)) 1 (AbcNumberFields.Lifts.mul_add_one_le_T n C₀) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_pos] with s hl ⟨ht, _, hJ⟩ p
  have hJ₂ : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.AbcNumberFields.Lifts.eventually_size_ratio_le_inv_pow_four (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ k,
    ((s.nS C₀ + 1 : ℕ) * (s.sz n C₀ k : ℝ)) / s.sz n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [AbcNumberFields.Lifts.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ⟨_, _, hb⟩ hJ k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ
  have base : (1 : ℝ) ≤ s.base n C₀ := (one_le_pow₀ hJ).trans (Nat.le_ceil _)
  have hpow : (1 : ℝ) ≤ (s.base n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.nS C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.nS C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have big : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.base n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.sz, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.base n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.base n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.base n C₀ : ℝ) ^ k * s.base n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.AbcNumberFields.Lifts.ev_mesh : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, (s.th 16 : ℝ) = s.ti 16 ∧ s.ti 16 * s.lam ^ 4 ≤ 1 ∧ s.ti 16 ≤ 1 ∧ s.ti 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.ti 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.ti 16 ≤ 1 / 2 := by
  filter_upwards [AbcNumberFields.Lifts.ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J 80 60 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 324 4 11 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 2 0 16 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hl hJ h₁ h₂
  have pos : 0 < s.lam := by linarith
  have posJ : 0 < s.J := lt_of_lt_of_le (by positivity) hJ
  have ti₀ : ∀ c, 0 < s.ti c := fun c => by unfold Sc.ti; positivity
  have ti₁ : ∀ c, s.ti c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.ti 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (ti₀ 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.ti, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (ti₀ 16).le]
theorem _root_.AbcNumberFields.Lifts.ev_rise (a : ℕ)
    (hal0 : 2 * a + 3 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.er a * s.lam := by
  filter_upwards [AbcNumberFields.Lifts.ev_lam (43 ^ 2) (2 * (a + 1)) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_pos] with s h ⟨ht, hl, _⟩
  clear hal0
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.er, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end AbcFoundations.JetTheory.MinimizerSplitting
