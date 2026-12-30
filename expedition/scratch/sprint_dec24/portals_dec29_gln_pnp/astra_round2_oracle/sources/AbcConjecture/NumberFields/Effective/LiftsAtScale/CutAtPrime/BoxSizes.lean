module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Stability
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Operations
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.BoxShifts

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalCut
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LocalPeriod
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : Sizes s m q q')
include h
end Box
theorem _root_.AbcNumberFields.LiftsT.ev_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ p : PrimeWindow₂ C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [AbcNumberFields.LiftsT.ev_J_ge 7 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hJ p
  exact_mod_cast (hJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.AbcNumberFields.LiftsT.eventually_ok_prime_pow_atScale (n C₀ : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ p : PrimeWindow₂ C₀ s.J,
    Ok ((p.1 : ℕ) ^ n) s.lam (AbcNumberFields.LiftsT.eta s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (AbcNumberFields.LiftsT.tt s) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_log_J_le,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_fano 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_t (n * (C₀ + 1)) (AbcNumberFields.LiftsT.mul_add_one_le_T_atScale n C₀),
    AbcNumberFields.LiftsT.ev_lam 1 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 80 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num))] with
    s hlogJ ⟨ht, htl, hlJ⟩ fano hn hl h80 hJ p
  have hJ0 : 0 < s.J := by linarith
  have hl0 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have logp : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (AbcNumberFields.LiftsT.tt s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (AbcNumberFields.LiftsT.tt s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hlogJ (by positivity)
  have ent : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (AbcNumberFields.LiftsT.tt s)) := by gcongr
      _ ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hl0.le, by unfold AbcNumberFields.LiftsT.eta; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, ent⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := fano _ _ (by positivity) share (ent.trans (by linarith))
    rw [Sc.ti, pow_one, pow_one, ← le_div_iff₀' hl0] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.AbcNumberFields.LiftsT.ev_sizes_LocalCut (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    Sizes s ((p.1 : ℕ) ^ n) (s.sz n C₀ k') (s.sz n C₀ k) := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_J_ge 18 (AbcNumberFields.LiftsT.T_num (by norm_num))] with
    s fit ⟨_, _, base⟩ hJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.base n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.base n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have le_sz : ∀ i, 1 ≤ i → s.base n C₀ ≤ s.sz n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_sz _ _ _, s.two_le_sz _ _ _, fun X hX => (fit _ X (le_sz k' (by omega)) hX).2 p,
    fun Y hY => (fit _ Y (le_sz k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.sz n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.sz, Sc.sz]
    push_cast
    have pow : (1 : ℝ) ≤ s.base n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.base n C₀ : ℝ) ^ k) * s.J ^ 5 := by gcongr; linarith
      _ = (s.base n C₀ : ℝ) ^ k * (18 * s.J ^ 5) := by ring
      _ ≤ (s.base n C₀ : ℝ) ^ k * s.base n C₀ := by gcongr
      _ ≤ (s.base n C₀ : ℝ) ^ k' := by rw [← pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end AbcFoundations.JetTheory.LocalCut
