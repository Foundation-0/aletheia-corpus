module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.MeetProjection
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.MeetProjection
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.Periodicity
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.Middle
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone LocalPeriod
private theorem ex_succ {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem ex_pos (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem ex_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem base_le_sz (s : Sc) (n C₀ k : ℕ) : s.base n C₀ ≤ s.sz n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem sqrt_div_rho {s : Sc} {n C₀ p : ℕ} (h : AbcNumberFields.LiftsT.Num s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / (AbcNumberFields.LiftsT.rho s) (2 * a)) = (AbcNumberFields.LiftsT.er s) a * s.lam := by
  have ht : 0 < (AbcNumberFields.LiftsT.tt s) := by linarith [h.t_ge]
  have := h.lam_pos
  rw [(h.one_le_rho _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold AbcNumberFields.LiftsT.er; positivity), AbcNumberFields.LiftsT.er, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.AbcNumberFields.LiftsT.per_loc
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense] (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s))
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (NameSampleSpace → ZMod (s.sz n C₀ (ex n j + 1))) → W.M.F), Sh T j δ yo →
    Per T s j δ (s.sz n C₀ (ex n j)) yo → ShiftPeriodic T j (10 * δ + 1) (2 * s.sz n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [AbcNumberFields.LiftsT.ev_num n h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (by omega : 1 ≤ C₀)] with s num fit p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_sz (ex_le n j)
  have fit' := fun (Y : NameSampleSpace → ZMod (s.sz n C₀ (ex n j))) hY =>
    (fit _ Y (by rw [ex_pos n j]; exact base_le_sz s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, uE, -⟩ := exists_indep (ZMod (s.sz n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', uE', iE'⟩ := exists_indep (ZMod (s.sz n C₀ (ex n j + 1))) uE.1
    exact dist_nonneg.trans (hS.up E' E (unif_pair uE' uE iE'))
  refine ⟨fun X V hX hi hV => (AbcNumberFields.LiftsT.per_one h hj hq hS hP fit' ?_ hX hi hV).trans (by linarith),
    fun X E hu => (AbcNumberFields.LiftsT.per_two h hj hq hS hP fit' ?_ hu).trans (by linarith)⟩
  · exact h.div_le (by exact_mod_cast NeZero.pos _) (by rw [ex_succ hj]; exact h.ratio _)
  · rw [ex_pos n j]
    exact_mod_cast h.P_div_sz _
theorem _root_.AbcNumberFields.LiftsT.three_loc (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 6 * a' + 9 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (j : ℕ), j < n → ∀ (yo : (NameSampleSpace → ZMod (s.sz n C₀ (ex n j + 1))) → W.M.F)
    (X : NameSampleSpace → ZMod (s.sz n C₀ (ex n j + 1))) (X' : NameSampleSpace → ZMod (s.sz n C₀ (ex n (j + 1) + 1))),
    Sh T j ((AbcNumberFields.LiftsT.er s) a * s.lam) yo → ShiftPeriodic T j ((AbcNumberFields.LiftsT.er s) a * s.lam) (2 * s.sz n C₀ (ex n (j + 1) + 1)) yo →
    Unif (pair X X') →
    let v := prZ X' ((AbcNumberFields.LiftsT.rho s) r • yo X ⊞₂ s.lN • FZ W (sh X (iv X')))
    nrm (pr0 v) ≤ (AbcNumberFields.LiftsT.er s) a * s.lam →
    ∃ yh, Mid T j ((AbcNumberFields.LiftsT.er s) a' * s.lam) yh ∧ ∀ E, Hat s E (iv X') → dist v (yh E) ≤ (AbcNumberFields.LiftsT.er s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [AbcNumberFields.LiftsT.ev_num n h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (by omega : 1 ≤ C₀),
    AbcNumberFields.LiftsT.ev_one_le (r + (2 * r + 1) + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 10 r (a' + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 30 (2 * r + 1) r (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 5 0 a' (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s num fit one ⟨pos, anti, _⟩ lin quad last p W _ T j hj yo X X' hS hP hu v hv
  clear hal0
  have h := num p
  have hl := h.lam_pos
  have ht : 0 < (AbcNumberFields.LiftsT.tt s) := by linarith [h.t_ge]
  obtain ⟨E₀, uE₀, nE₀⟩ := (fit _ X' (base_le_sz s n C₀ _) (unif_pair_iff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le_rho r
  have e₁ : 10 * ((AbcNumberFields.LiftsT.rho s) r * ((AbcNumberFields.LiftsT.er s) (r + (2 * r + 1) + 1) * s.lam)) ≤ (AbcNumberFields.LiftsT.er s) (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * (AbcNumberFields.LiftsT.tt s) ^ r * (AbcNumberFields.LiftsT.er s) (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * (AbcNumberFields.LiftsT.tt s) ^ r * (AbcNumberFields.LiftsT.er s) (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * (AbcNumberFields.LiftsT.rho s) r * s.lam * (AbcNumberFields.LiftsT.tt s)) * (5 * ((AbcNumberFields.LiftsT.rho s) r * ((AbcNumberFields.LiftsT.er s) (r + (2 * r + 1) + 1) * s.lam)))) ≤
      (AbcNumberFields.LiftsT.er s) (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * (AbcNumberFields.LiftsT.tt s) ^ (2 * r + 1) * (AbcNumberFields.LiftsT.er s) (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ (AbcNumberFields.LiftsT.er s) r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, AbcNumberFields.LiftsT.er, AbcNumberFields.LiftsT.er]; ring
  obtain ⟨yh, hM, hd⟩ := AbcNumberFields.LiftsT.three_lp h hj (h.log_card_sz (ex_le n j)) (h.P_div_sz _) (h.P_le_sz _) ρ₁ one e₁ e₂
    (sqrt_div_rho h (a' + 1)).le hS hP hu uE₀ nE₀ hv
  have fin : 5 * ((AbcNumberFields.LiftsT.er s) (a' + 1) * s.lam) ≤ (AbcNumberFields.LiftsT.er s) a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.AbcNumberFields.LiftsT.five_loc (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 2 * a' + 3 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (j : ℕ), j < n → ∀ (X' : NameSampleSpace → ZMod (s.sz n C₀ (ex n (j + 1) + 1))) (V : NameSampleSpace → ℤ),
    Unif X' → Indep X' V → Fit s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.sz n C₀ (ex n (j + 1))) →
    ∃ E₀, Hat s E₀ (iv X') ∧ ∀ E, Hat s E V →
      dist (prZ V ((AbcNumberFields.LiftsT.rho s) r • T.q j E₀ ⊞₂ s.lN • FZ W (sh X' V))) (s.lN • T.G (j + 1) E) ≤ (AbcNumberFields.LiftsT.er s) a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_num n h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_uniform_atScale n (by omega : 1 ≤ C₀),
    AbcNumberFields.LiftsT.ev_one_le (a' + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 4 0 a' (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 1 (2 * (a' + 1)) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s num fit one last hρ p W _ T j hj X' V hX hi hV hm
  clear hal0
  have h := num p
  obtain ⟨X₀, uX₀, nX₀⟩ := (fit _ X' (base_le_sz s n C₀ _) hX).2 p
  obtain ⟨L₀, uL₀, nL₀⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.one_le_rho (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.sz n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.P_le_sz (ex n (j + 1)), h.pow_le_P] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.sz n C₀ (ex n (j + 1) + 1))
  have hmq : (s.sz n C₀ (ex n (j + 1)) : ℝ) / s.sz n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.div_le (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.J_ge]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.sz n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, hE₀, hd⟩ := AbcNumberFields.LiftsT.five_lp h (T := T) hj (h.log_sz _ (ex_le n (j + 1))) (h.P_div_sz _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmq uX₀ nX₀ uL₀ nL₀
  refine ⟨E₀, hE₀, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lam_pos.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [sqrt_div_rho h]
  linarith
theorem _root_.AbcNumberFields.LiftsT.dbl_loc (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (x x' : (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : NameSampleSpace → ℤ) (Q : ℤ) (E' : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)),
    IsNormalPoint x → IsNormalPoint x' → ShiftLe x (FZ W) → ShiftLe x' (FZ W) → Loc X → Loc Y → Fit s n C₀ (fun ω => X ω + Q * Y ω) →
    Unif E' → Indep E' (fun ω => X ω + Q * Y ω) → pr (fun ω => E' ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Unif (pair E₁ E₂) ∧ pr (fun ω => E₁ ω ≠ rs _ X ω ∨ E₂ ω ≠ rs _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, Hat s E (fun ω => X ω + Q * Y ω) →
        dist (prZ (fun ω => X ω + Q * Y ω) (x (ln E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.ti c := by
  filter_upwards [AbcNumberFields.LiftsT.ev_num n h₀,
    AbcNumberFields.LiftsT.ev_kap (c + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_ti_le_atScale 8 0 c (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ fit uE' hi nE'
  clear hbe0
  obtain ⟨L₀, uL₀, nL₀⟩ := fit.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := AbcNumberFields.LiftsT.dbl_lp (num p) hx hx' le uL₀ nL₀ uE' hi nE'
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (kap_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end AbcFoundations.JetTheory
