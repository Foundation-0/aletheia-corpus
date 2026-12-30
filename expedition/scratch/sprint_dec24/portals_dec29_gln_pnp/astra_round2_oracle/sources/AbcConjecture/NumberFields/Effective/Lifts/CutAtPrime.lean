module
public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.FirstShadow
import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.TwoSidedOrder
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.CutAtPrime.BoxSizes
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone LocalCut
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [W.IsDense]
private theorem _root_.AbcNumberFields.Lifts.ev_sqrt (c : ℝ) (b : ℕ)
    (hT : c ≤ AbcNumberFields.Lifts.LiftLevel.T) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ x : ℝ,
    x ≤ c * s.t * s.er (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.er b * s.lam := by
  filter_upwards [AbcNumberFields.Lifts.eventually_mul_pow_mul_er_le c 1 (2 * b) hT,
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.ev_lam_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.er b ^ 2 = s.er (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.AbcNumberFields.Lifts.one_loc (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hal0 : 2 * a' + 5 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (p : PrimeWindow₂ C₀ s.J)
    (W : ResData p.1) [W.IsDense] (T : Tower W n s.lam s.eta) (j : ℕ), j < n →
    ∀ B : Box (s.sz n C₀ (ex n j + 1)) (s.sz n C₀ (ex n j)), ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
      (∀ E, Hat s E (iv B.Y) → dist z (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E) ≤ 1) ∧
      (nrm (pr0 (cQ (thetaNNReal s.eta s.lam) B z)) ≤ s.er a * s.lam →
        Sh T j (s.er a' * s.lam) (readOn B.X6 (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_prime h₀,
    AbcNumberFields.Lifts.eventually_ok_prime_pow n C₀,
    AbcNumberFields.Lifts.ev_sizes_LocalCut n h₀,
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_sqrt 40 (a' + 1) (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_er_le 3 0 a' (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_one_le (a' + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_one_le (2 * (a' + 1) + 1 + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))] with s hp ok sz ⟨ht, htl, _⟩ root last one one' p W _ T j hj B
  clear hal0
  have hl : 0 < s.lam := by linarith
  have cost : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, fz, near, main⟩ := one_core (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [cost] at near main
  refine ⟨z, fz, fun E hE => (near E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.er (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.AbcNumberFields.Lifts.four_loc (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hal0 : 4 * a' + 11 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (p : PrimeWindow₂ C₀ s.J)
    (W : ResData p.1) [W.IsDense] (T : Tower W n s.lam s.eta) (j : ℕ), j < n →
    ∀ (B : Box (s.sz n C₀ (ex n (j + 1) + 1)) (s.sz n C₀ 1)) (δ : ℝ) (yh), Mid T j δ yh →
    ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
      (∀ E₁ E₂, Hat s E₁ (iv B.X) → Hat s E₂ (iv B.Y) → dist z (yh E₁ ⊞₂ s.lN • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.er a * s.lam → nrm (pr0 (cQ (thetaNNReal s.eta s.lam) B z)) ≤ s.er a * s.lam →
        nrm (pr0 (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z))) ≤ s.er a * s.lam →
        ∀ E, Hat s E (iv B.X6) → dist (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z)) (T.q j E) ≤ s.er a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_prime h₀,
    AbcNumberFields.Lifts.eventually_ok_prime_pow n C₀,
    AbcNumberFields.Lifts.ev_sizes_LocalCut n h₀,
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_sqrt 320 b (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_sqrt 572 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_er_le 17 0 a' (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_one_le (2 * b + 1 + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.ev_t (2 * √(n + 1)) (AbcNumberFields.Lifts.two_mul_sqrt_add_one_le_T n)] with
    s hp ok sz ⟨ht, htl, _⟩ root root' last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hal0
  have hl : 0 < s.lam := by linarith
  have cost : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, fz, near, main⟩ := four_core (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, cost] at near main
  refine ⟨z, fz, fun E₁ E₂ h₁ h₂ => (near E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.er (2 * b + 1 + 1) * s.lam with hx
  have xy : x ≤ s.er b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have yc : s.er b * s.lam ≤ s.er c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have yt : s.er b * s.lam ≤ s.lam * s.t := by
    have : s.er b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := root' (22 * (s.er b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.er b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.er b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have last' := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at last'
  linarith
end AbcFoundations.JetTheory
