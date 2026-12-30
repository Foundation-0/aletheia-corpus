module
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.BandCurves
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Lift
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Basic

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
theorem _root_.AbcNumberFields.LiftsT.eventually_window_atScale : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, WindowParameterBounds (AbcNumberFields.LiftsT.eta s) s.lam := by
  filter_upwards [AbcNumberFields.LiftsT.ev_t 3 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s ht hl
  have h : (AbcNumberFields.LiftsT.tt s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (AbcNumberFields.LiftsT.tt s)⁻¹ := by positivity
  refine win (by change 0 < (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2; positivity) ?_ hl
  change (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.AbcNumberFields.LiftsT.ev_sqrt_wd : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, (AbcNumberFields.LiftsT.tt s)⁻¹ / 2 ≤ √(wd (AbcNumberFields.LiftsT.eta s)) ∧ √(wd (AbcNumberFields.LiftsT.eta s)) ≤ (AbcNumberFields.LiftsT.tt s)⁻¹ := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s h ht
  have h0 : 0 < (AbcNumberFields.LiftsT.tt s)⁻¹ := by positivity
  have e : (AbcNumberFields.LiftsT.eta s) = (AbcNumberFields.LiftsT.tt s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.wd_le⟩⟩
  have := h.wd_ge
  rw [e] at this ⊢
  nlinarith
theorem _root_.AbcNumberFields.LiftsT.ev_slope : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, 0 ≤ (1 + 3 / √(AbcNumberFields.LiftsT.tt s)) * lo (AbcNumberFields.LiftsT.eta s) s.lam * wd (AbcNumberFields.LiftsT.eta s) ∧
    (1 + 3 / √(AbcNumberFields.LiftsT.tt s)) * lo (AbcNumberFields.LiftsT.eta s) s.lam * wd (AbcNumberFields.LiftsT.eta s) ≤ s.lam := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(AbcNumberFields.LiftsT.tt s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(AbcNumberFields.LiftsT.tt s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (AbcNumberFields.LiftsT.eta s) s.lam := by linarith [h.lo_ge]
  have h₄ : 0 ≤ wd (AbcNumberFields.LiftsT.eta s) := by linarith [h.wd_ge, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(AbcNumberFields.LiftsT.tt s)) * lo (AbcNumberFields.LiftsT.eta s) s.lam * wd (AbcNumberFields.LiftsT.eta s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.wd_le, h.small]
    _ = s.lam := by ring
section Ga
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n j : ℕ} {lam η α : ℝ} (T : Tower W n lam η)
end Ga
end AbcFoundations.JetTheory.Double
