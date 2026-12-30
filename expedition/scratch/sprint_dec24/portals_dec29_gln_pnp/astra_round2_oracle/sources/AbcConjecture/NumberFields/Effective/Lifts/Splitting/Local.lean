module
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerError
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.SizesAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.Lifts.LevelZeroCurves
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Operations.Clipping
public import AbcConjecture.NumberFields.Effective.Lifts.Splitting.NumericalBounds
public import AbcConjecture.NumberFields.Effective.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.Clipping

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
section Hat
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end Hat
theorem _root_.AbcNumberFields.Lifts.ev_hat_Split (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.sz n C₀ (k + 1)) (s.sz n C₀ k), ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E (iv B.Y) ∧
      Indep B.X (pair B.Y E) ∧ (∀ v, variableMap₂ (B.g v) E = E) ∧ ∀ v ≤ s.nS C₀ + 1,
      pr (fun ω => res p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ res p.1 n (sh B.X (fun ω => v * iv B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_fit_of_uniform n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.Fit_hat,
    AbcNumberFields.Lifts.eventually_size_ratio_le_inv_pow_four n h₀,
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num))] with s fit hat wrap hJ p k hk B
  obtain ⟨hX, hY, hi⟩ := unif_pair_iff.1 (B.unif (s.two_le_sz _ _ _) (s.two_le_sz _ _ _))
  obtain ⟨E₀, hE₀⟩ := hat (fit _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, iE, gE⟩ := exists_hat_off B hE₀
  refine ⟨E, hE, iE, gE, fun v hv => (prob_residue_shift_ne_le hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.nS C₀ + 1 : ℕ) * (s.sz n C₀ k : ℝ)) / s.sz n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one] <;> linarith)
theorem _root_.AbcNumberFields.Lifts.ev_mod (n C₀ : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam s.eta), ∀ j < n, ∀ L L', Unif L → Unif L' → pr (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [AbcNumberFields.Lifts.ev_fano 2 (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_log_pow n C₀,
    AbcNumberFields.Lifts.ev_window,
    AbcNumberFields.Lifts.ev_lam_ge 8 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num))] with s fano log ⟨_, hi⟩ hl hJ p W _
    T j hj L L' hL hL' h
  have half : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have near := mod_near (T.q_normalPoint j hj).eqv (le_iff.1 (T.q_le j hj)) hL hL' h half
  have cost := fano _ _ (by positivity) le_rfl (log p)
  have small : s.ti 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at near
  refine near.trans (le_trans ?_ (cost.trans small))
  gcongr
  nlinarith
theorem _root_.AbcNumberFields.Lifts.eventually_dist_Phi_clip_le (n C₀ : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam s.eta), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, Unif (pair E₁ E₂) →
    dist (Phi T j E₁ E₂ c) ((Phi T j E₁ E₂ c).clip a) ≤ s.ti 17 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_dist_clip_le₃ 17 (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_window,
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_t (1600 * (n + 1)) (AbcNumberFields.Lifts.T_1600 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := unif_pair_line hE c
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hL
  have hG : nrm (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.G_nrm j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : nrm (Phi T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (nrm_nonneg _) (by linarith)
    linarith [nrm_box_le (T.q j (ln E₁ E₂ c)) (hiN s.eta s.lam • T.G j E₂), nrm_smul (hiN s.eta s.lam) (T.G j E₂),
      T.q_nrm j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.Phi_subG j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.AbcNumberFields.Lifts.eventually_hiN_mul_dist_clip_le : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ {L : Type} [RkLat L] (x : Fil L) (a : ℝ≥0), HasSubGaussianMoments x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * nrm x ^ 2 ≤ a ^ 2 → hiN s.eta s.lam * dist x (x.clip a) ≤ s.ti 17 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_dist_clip_le₃ 19 (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 2 1 17 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_window,
    AbcNumberFields.Lifts.ev_pos] with s clip ti ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have near := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi near dist_nonneg (by linarith)).trans (by simpa using ti)
end AbcFoundations.JetTheory.MinimizerSplitting
