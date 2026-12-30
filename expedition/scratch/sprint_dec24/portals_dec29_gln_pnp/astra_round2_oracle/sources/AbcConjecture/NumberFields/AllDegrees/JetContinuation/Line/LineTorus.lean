import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement
import AbcConjecture.Foundations.WittJets.LevelOperators.TwoPlanes.BaseRelation

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

private theorem update_smul (c s : Witt p) (v : WittVec p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem level_keeps_zeta_of_le_span {a : ℕ} (ha : a ≠ 0) {N : Sm p m} (hN : N.FG) (h : N ≤ sp (eA 0)) :
    (X.nl a).Keeps (X.ζ N) := by
  have homog := SplitModules.homog_single (N := N) (N' := ⊥) (a := a)
    (h.trans (SplitModules.span_frame_le_hyperplane 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at homog
  exact X.weightedLevel_keeps_zeta_of_homog (.inl hN) homog

private theorem over_tor {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (Kb p)ˣ) {y : Ω.F} (hy : X.Over {N | LivesOffFrameVector 1 0 N} y) :
    X.Over {N | LivesOffFrameVector 1 0 N} (ofUnit ((X.nl a).tor p D r) • y) := by
  refine ExactModuleSystem.Over.unit ?_ hy
  rw [Lvl.tor_val]
  refine ExactModuleSystem.OverOp.fn ?_ ?_ _
  · rw [X.nl_up_eq_zeta_span_eA]
    exact ExactModuleSystem.Over.zeta (SplitModules.livesOffFrameVector_of_ne ha).1
  · rw [X.nameLevel_down]
    exact ExactModuleSystem.Over.zeta (SplitModules.livesOffFrameVector_of_ne ha).2

theorem lineTorus : LineTorus := by
  intro lim cancel ultralimitOperator p _ m Ω κ X O a t v j y ha hv0 hj ⟨hy, hmod⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have fixZ : ∀ D, ofUnit ((X.nl a).tor p D (rootUnit D t)) • X.ζ (ln (eA 0) (m + 1 - j)) =
      X.ζ (ln (eA 0) (m + 1 - j)) := fun D =>
    TwoPlanes.tor_fix (level_keeps_zeta_of_le_span ha (fg_line _ _) (SplitModules.ln_le_span_singleton₂ _ _)) D _
  have fixE : ∀ D, ofUnit ((X.nl a).tor p D (rootUnit D t)) • X.ζ (sp (eA 0)) = X.ζ (sp (eA 0)) := fun D =>
    TwoPlanes.tor_fix (level_keeps_zeta_of_le_span ha (Submodule.fg_span_singleton _) le_rfl) D _
  have moved : ∀ D, (ofUnit ((X.nl a).tor p D (rootUnit D t)) • y ⊞₂ X.ζ (ln (eA 0) (m + 1 - j))) ⊞₂ X.ζ (sp (eA 0)) =
      ofUnit ((X.nl a).tor p D (rootUnit D t)) • O.pt ((p : Witt p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (sp (eA 0)) := by
    intro D
    calc _ = ofUnit ((X.nl a).tor p D (rootUnit D t)) •
          ((y ⊞₂ X.ζ (ln (eA 0) (m + 1 - j))) ⊞₂ X.ζ (sp (eA 0))) := by
          rw [ValuePreservingAut.smul_box, ValuePreservingAut.smul_box, fixZ, fixE]
      _ = _ := by rw [hmod, ValuePreservingAut.smul_box, fixE]
  have h0 : ((p : Witt p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hv0]
  obtain ⟨c, hc⟩ := O.torus a t _ ha h0
  rw [update_smul] at hc
  have tends : ∀ᶠ D in atTop, Near ((ofUnit ((X.nl a).tor p D (rootUnit D t)) • y ⊞₂ X.ζ (ln (eA 0) (m + 1 - j))) ⊞₂
      X.ζ (sp (eA 0))) (O.pt ((p : Witt p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : Kb p) * v a)) ⊞₂
      X.ζ (sp (eA 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [moved]
    refine (hD.box (Near.refl _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 tends
  have cauchy : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, Near (ofUnit ((X.nl a).tor p D (rootUnit D t)) • y)
      (ofUnit ((X.nl a).tor p D' (rootUnit D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (over_tor ha D _ hy) (over_tor ha D' _ hy) ?_
    refine ((hD₀ D hD).trans (hD₀ D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 cauchy
  refine ⟨y', ⟨ultralimitOperator p m Ω κ X _ _ y' (fun D => over_tor ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, tends⟩
  simpa using (hD.box (Near.refl (X.ζ (ln (eA 0) (m + 1 - j))) le_rfl)).box (Near.refl (X.ζ (sp (eA 0))) le_rfl)

end AbcNumberFields.DegreeFree.Continued.Line
