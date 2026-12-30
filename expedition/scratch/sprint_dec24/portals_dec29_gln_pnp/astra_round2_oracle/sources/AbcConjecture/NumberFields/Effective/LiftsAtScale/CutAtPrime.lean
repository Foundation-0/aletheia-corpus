module
public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.FirstShadow
import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.TwoSidedOrder
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.CutAtPrime.TwoSidedOrder
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LocalCut
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [W.IsDense]
private theorem _root_.AbcNumberFields.LiftsT.ev_sqrt (c : ℝ) (b : ℕ)
    (hT : c ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.T) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ x : ℝ,
    x ≤ c * (AbcNumberFields.LiftsT.tt s) * (AbcNumberFields.LiftsT.er s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (AbcNumberFields.LiftsT.er s) b * s.lam := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale c 1 (2 * b) hT,
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_lam_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (AbcNumberFields.LiftsT.er s) b ^ 2 = (AbcNumberFields.LiftsT.er s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.AbcNumberFields.LiftsT.one_loc (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 2 * a' + 5 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J)
    (W : ResData p.1) [W.IsDense] (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (j : ℕ), j < n →
    ∀ B : Box (s.sz n C₀ (ex n j + 1)) (s.sz n C₀ (ex n j)), ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
      (∀ E, Hat s E (iv B.Y) → dist z (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E) ≤ 1) ∧
      (nrm (pr0 (cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B z)) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam →
        Sh T j ((AbcNumberFields.LiftsT.er s) a' * s.lam) (readOn B.X6 (prZ B.X6 (cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_prime h₀,
    AbcNumberFields.LiftsT.eventually_ok_prime_pow_atScale n C₀,
    AbcNumberFields.LiftsT.ev_sizes_LocalCut n h₀,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_sqrt 40 (a' + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 3 0 a' (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_one_le (a' + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_one_le (2 * (a' + 1) + 1 + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s hp ok sz ⟨ht, htl, _⟩ root last one one' p W _ T j hj B
  clear hal0
  have hl : 0 < s.lam := by linarith
  have cost : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, fz, near, main⟩ := AbcNumberFields.LiftsT.one_core (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [cost] at near main
  refine ⟨z, fz, fun E hE => (near E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (AbcNumberFields.LiftsT.tt s) * ((AbcNumberFields.LiftsT.er s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (AbcNumberFields.LiftsT.tt s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.AbcNumberFields.LiftsT.four_loc (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 4 * a' + 11 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J)
    (W : ResData p.1) [W.IsDense] (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (j : ℕ), j < n →
    ∀ (B : Box (s.sz n C₀ (ex n (j + 1) + 1)) (s.sz n C₀ 1)) (δ : ℝ) (yh), Mid T j δ yh →
    ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
      (∀ E₁ E₂, Hat s E₁ (iv B.X) → Hat s E₂ (iv B.Y) → dist z (yh E₁ ⊞₂ s.lN • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (AbcNumberFields.LiftsT.er s) a * s.lam → nrm (pr0 (cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B z)) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam →
        nrm (pr0 (prZ B.X6 (cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B z))) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam →
        ∀ E, Hat s E (iv B.X6) → dist (prZ B.X6 (cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B z)) (T.q j E) ≤ (AbcNumberFields.LiftsT.er s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_prime h₀,
    AbcNumberFields.LiftsT.eventually_ok_prime_pow_atScale n C₀,
    AbcNumberFields.LiftsT.ev_sizes_LocalCut n h₀,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_sqrt 320 b (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_sqrt 572 c (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 17 0 a' (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_one_le (2 * b + 1 + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_t (2 * √(n + 1)) (AbcNumberFields.LiftsT.two_mul_sqrt_add_one_le_T_atScale n)] with
    s hp ok sz ⟨ht, htl, _⟩ root root' last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hal0
  have hl : 0 < s.lam := by linarith
  have cost : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, fz, near, main⟩ := AbcNumberFields.LiftsT.four_core (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, cost] at near main
  refine ⟨z, fz, fun E₁ E₂ h₁ h₂ => (near E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (AbcNumberFields.LiftsT.er s) (2 * b + 1 + 1) * s.lam with hx
  have xy : x ≤ (AbcNumberFields.LiftsT.er s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have yc : (AbcNumberFields.LiftsT.er s) b * s.lam ≤ (AbcNumberFields.LiftsT.er s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have yt : (AbcNumberFields.LiftsT.er s) b * s.lam ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := by
    have : (AbcNumberFields.LiftsT.er s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (AbcNumberFields.LiftsT.tt s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := root' (22 * ((AbcNumberFields.LiftsT.er s) b * s.lam) * (4 * (s.lam * (AbcNumberFields.LiftsT.tt s)) + 22 * ((AbcNumberFields.LiftsT.er s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((AbcNumberFields.LiftsT.er s) b * s.lam)) (s.lam * (AbcNumberFields.LiftsT.tt s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have last' := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at last'
  linarith
end AbcFoundations.JetTheory
