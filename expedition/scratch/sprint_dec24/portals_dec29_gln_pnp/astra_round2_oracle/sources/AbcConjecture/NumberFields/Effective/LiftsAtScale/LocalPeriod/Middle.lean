module
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.ShadowBounds
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.LocalPeriod.ShadowBounds
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.CombinedBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : AbcNumberFields.LiftsT.Num s n C₀ p)
  {T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
theorem _root_.AbcNumberFields.LiftsT.nrm_F_le {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : nrm (s.lN • FZ W E) ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := by
  rw [nrm_smul, h.coe_lN_eq_lam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_ge])).2 h.lam_pos.le
  rw [norm_sq_varFiltration hE.1, hE.H, ZMod.card]
  exact h.log_P
include hj
omit [W.IsDense] in
theorem _root_.AbcNumberFields.LiftsT.nrm_G_le {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : nrm (hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E) ≤ 2 * s.lam * (AbcNumberFields.LiftsT.tt s) := by
  rw [nrm_smul]
  refine mul_le_mul h.hi_mem.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.t_ge])).2 (nrm_nonneg _)
    (by linarith [h.lam_pos])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.G_nrm j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.wd_le, h.n_le, h.t_ge]
omit [W.IsDense] in
theorem _root_.AbcNumberFields.LiftsT.nrm_q_le {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : nrm (T.q j E) ≤ 2 * s.lam * (AbcNumberFields.LiftsT.tt s) := by
  refine (T.q_nrm j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lam_pos]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.t_ge], by nlinarith [h.n_le, h.t_ge]⟩
theorem _root_.AbcNumberFields.LiftsT.three_lp {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (hPq : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * (AbcNumberFields.LiftsT.tt s)) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (NameSampleSpace → ZMod q) → W.M.F} {X : NameSampleSpace → ZMod q} {X' : NameSampleSpace → ZMod q'}
    (hS : Sh T j δ yo) (hP : ShiftPeriodic T j δ (2 * q') yo) (hu : Unif (pair X X')) {E₀ : NameSampleSpace → ZMod (p ^ n)}
    (uE₀ : Unif E₀) (nE₀ : pr (fun ω => E₀ ω ≠ rs _ (iv X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hv : nrm (pr0 (prZ X' (ρ • yo X ⊞₂ s.lN • FZ W (sh X (iv X'))))) ≤ δ) :
    ∃ yh, Mid T j (5 * ε) yh ∧
      ∀ E, Hat s E (iv X') → dist (prZ X' (ρ • yo X ⊞₂ s.lN • FZ W (sh X (iv X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨uX, -, iX⟩ := unif_pair_iff.1 hu
  obtain ⟨s5, s4⟩ := h.share 4
  obtain ⟨s4', s3⟩ := h.share 3
  have hρ' : (1 : ℝ) ≤ ρ := hρ
  have hρδ : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hρ'
  have hρ1 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := mul_nonneg h.lam_pos.le (by linarith [h.t_ge])
  have hlt' : s.lam * (AbcNumberFields.LiftsT.tt s) ≤ ρ * (s.lam * (AbcNumberFields.LiftsT.tt s)) := le_mul_of_one_le_left hlt hρ'
  have eqv : Eqv (projectedShadow s.lN ρ yo : (NameSampleSpace → ZMod (p ^ n)) → W.M.F) := projectedShadow_eqv s.lN ρ hS.eqv
  have up := projectedShadow_up hj hS.eqv hP (by linarith) s.lN ρ
  obtain ⟨E₁, uE₁, iE₁, nE₁⟩ := exists_hat_indep (V := rs (p ^ n) (iv X')) iX.symm (by fun_of) uE₀
  replace nE₁ := nE₁.trans nE₀
  have d₁ := AbcNumberFields.LiftsT.projectedShadow_near hj h hS (ρ := ρ) hq hP (by linarith [h.pow_le_P]) (by linarith) uX uE₁ iE₁.symm
    (nE₁.trans (by linarith))
  have hν : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → nrm (pr0 (projectedShadow s.lN ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [projInvariant_eq_of_equivariant eqv hE uE₁]
    refine (norm_invariantProj_le_add_dist _ _).trans ((add_le_add hv ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := AbcNumberFields.LiftsT.low_lp hj h hS hPq hρ (D := 3 * ρ * s.lam * (AbcNumberFields.LiftsT.tt s)) (fun E E' hE hE' => by
    refine (nrm_box_le _ _).trans ?_
    rw [nrm_smul]
    linarith [AbcNumberFields.LiftsT.nrm_F_le (W := W) h hE', mul_le_mul_of_nonneg_left (AbcNumberFields.LiftsT.nrm_q_le (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN (AbcNumberFields.LiftsT.eta s) s.lam)
    (h.hi_mem.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hρ')) up
    (fun E E' hE => by simpa only [mul_smul] using projectedShadow_per hj hS.eqv hP (by linarith) s.lN ρ hE)
    (D := 3 * ρ * s.lam * (AbcNumberFields.LiftsT.tt s)) (fun E E' hE hE' => by
      refine (nrm_box_le _ _).trans ?_
      rw [mul_smul, nrm_smul ρ]
      linarith [show nrm (s.lam.toNNReal • FZ W E) ≤ _ from AbcNumberFields.LiftsT.nrm_F_le h hE,
        mul_le_mul_of_nonneg_left (AbcNumberFields.LiftsT.nrm_G_le (T := T) h hj hE') ρ.coe_nonneg]) hν
  refine ⟨projectedShadow s.lN ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := near h.two_le_J h.log_card_P eqv up uE₁ hE.1
    ((prob_le_add nE₁ hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.kap_weight (ϱ := s.lN) (by rw [h.coe_lN_eq_lam]; linarith [h.lam_pos])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end AbcFoundations.JetTheory.LocalPeriod
