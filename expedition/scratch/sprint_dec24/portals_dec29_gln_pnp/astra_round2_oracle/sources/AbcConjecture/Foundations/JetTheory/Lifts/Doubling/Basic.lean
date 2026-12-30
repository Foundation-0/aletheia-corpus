module

public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.BandCurves
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
open HCone

theorem prob_le_add_of_imp_or {A B B' : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : pr A ≤ pr B + pr B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem varMove_inv_varMove_self {Γ : Type} (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g⁻¹ (variableMap₂ g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem uniform_linearForm {m : ℕ} [NeZero m] {E₁ E₂ : NameSampleSpace → ZMod m} (h : Unif (pair E₁ E₂)) (c : ℤ) : Unif (ln E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := unif_pair_iff.1 h
  exact (Indep.shear h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem hat_back {s : Sc} {m : ℕ} [NeZero m] {E : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} {g : Ren} (h : Hat s E (variableMap₂ g V))
    (hV : Loc V) : Hat s (variableMap₂ g⁻¹ E) V := by
  simpa only [varMove_inv_varMove_self] using h.variableMap₆ (hV.variableMap₅ g) g⁻¹

theorem hat_shift {s : Sc} (hJ : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : NameSampleSpace → ZMod m} {X Y : NameSampleSpace → ℤ} {g : Ren} {v : ℤ}
    (hE : Unif (pair E₁ E₂)) (h : pr (fun ω => E₁ ω ≠ rs _ X ω ∨ E₂ ω ≠ rs _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : pr (fun ω => variableMap₂ g (pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    Hat s (ln E₁ E₂ v) (variableMap₂ g X) ∧ Hat s E₂ (variableMap₂ g Y) := by
  have hJ0 : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ hJ0.ne', one_mul]
  have key : ∀ B : NameSampleSpace → Prop, (∀ ω, E₁ ω = rs m X ω → E₂ ω = rs m Y ω → variableMap₂ g X ω = X ω + v * Y ω →
      variableMap₂ g Y ω = Y ω → ¬ B ω) → pr B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (prob_le_add_of_imp_or fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra hne
    simp only [not_or, not_not, Prod.ext_iff] at hne
    exact hB ω hne.1.1 hne.1.2 hne.2.1 hne.2.2 hω
  refine ⟨⟨uniform_linearForm hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (unif_pair_iff.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [ln, rs, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [rs, h₂, h₄, not_not]

theorem share_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : PrimeWindow₂ C₀ J → Prop} (h : Most ε Q) (hn : 0 < nP C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem nrm_box_le {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (x y : X) : nrm (x ⊞₂ y) ≤ nrm x + nrm y := by
  simpa only [box_zero, nrm] using dist_box x y 0 0

theorem abs_nrm_sub_le {X : Type*} [MetricSpace X] [HCone X] (x y : X) : |nrm x - nrm y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_center_self₂ {L : Type*} [RkLat L] (hm : mass L = 1) (y : Fil L) : dist y.ctr y = |y.mean| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Fil.dist_sq_eq_dist_centered_sq_add hm, Fil.centered_centered hm, Fil.mean_centered hm]
  simp

structure WindowParameterBounds (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  wd_ge : η / 2 ≤ wd η
  wd_le : wd η ≤ η
  exp_le : Real.exp (wd η) ≤ 1 + η
  lo_ge : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hi η l - lo η l ≤ (1 + η) * lo η l * wd η

theorem win {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : WindowParameterBounds η l := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := Par.wd_le (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ wd η := by linarith
  have hhi : hi η l = lo η l * Real.exp (wd η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [wd, Real.exp_log (by positivity), hi, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have hexp : Real.exp (wd η) - 1 ≤ Real.exp (wd η) * wd η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-wd η)) (Real.exp_pos (wd η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc hi η l - lo η l = lo η l * (Real.exp (wd η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * wd η) := by
        gcongr
        · linarith
        · exact hexp.trans (by gcongr)
    _ = _ := by ring

theorem eventually_windowParameterBounds : ∀ᶠ s : Sc in adm, WindowParameterBounds s.eta s.lam := by
  filter_upwards [ev_t 3, ev_lam_ge 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine win (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem ev_sqrt_wd : ∀ᶠ s : Sc in adm, s.t⁻¹ / 2 ≤ √(wd s.eta) ∧ √(wd s.eta) ≤ s.t⁻¹ := by
  filter_upwards [eventually_windowParameterBounds, ev_t 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.eta = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.wd_le⟩⟩
  have := h.wd_ge
  rw [e] at this ⊢
  nlinarith

theorem ev_slope : ∀ᶠ s : Sc in adm, 0 ≤ (1 + 3 / √s.t) * lo s.eta s.lam * wd s.eta ∧
    (1 + 3 / √s.t) * lo s.eta s.lam * wd s.eta ≤ s.lam := by
  filter_upwards [eventually_windowParameterBounds, ev_t 1, ev_lam_ge 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.eta s.lam := by linarith [h.lo_ge]
  have h₄ : 0 ≤ wd s.eta := by linarith [h.wd_ge, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.eta s.lam * wd s.eta ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.wd_le, h.small]
    _ = s.lam := by ring

section Ga
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n j : ℕ} {lam η α : ℝ} (T : Tower W n lam η)

theorem Ga_one_eq_G_succ (j : ℕ) : T.TowerInterpolant j 1 = T.G (j + 1) := by
  funext E
  simp [Tower.TowerInterpolant, boxConvexCombination]

theorem isNormalPoint_Ga (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : IsNormalPoint (T.TowerInterpolant j α) := T.mix_normalPoint j hj α hα
theorem Ga_le_FZ (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : ShiftLe (T.TowerInterpolant j α) (FZ W) := T.mix_le j hj α hα

theorem norm_interpolation_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ wd η) {E} (hE : Unif E) :
    nrm (T.TowerInterpolant j α E) ≤ √(n * wd η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.mix_nrm j hj α hα E hE).2.1.trans (by gcongr))

theorem nrm_G_le (hj : j ≤ n) (hw : 0 ≤ wd η) {E} (hE : Unif E) : nrm (T.G j E) ≤ √(n * wd η) :=
  Real.le_sqrt_of_sq_le ((T.G_nrm j hj E hE).1.trans_le (by gcongr))

theorem dist_interpolation_succ (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : Unif E) :
    dist (T.TowerInterpolant j α E) (T.G (j + 1) E) = (1 - α) * √(wd η) := by
  have h := congrArg (√·) (T.mix_nrm j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [Tower.TowerInterpolant, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end Ga

end AbcFoundations.JetTheory.Double
