module
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.BandCurves
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Basic

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Double
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
theorem _root_.AbcNumberFields.Lifts.eventually_window₂ : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, WindowParameterBounds s.eta s.lam := by
  filter_upwards [AbcNumberFields.Lifts.ev_t 3 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine win (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.AbcNumberFields.Lifts.ev_sqrt_wd : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, s.t⁻¹ / 2 ≤ √(wd s.eta) ∧ √(wd s.eta) ≤ s.t⁻¹ := by
  filter_upwards [AbcNumberFields.Lifts.eventually_window₂,
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.eta = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.wd_le⟩⟩
  have := h.wd_ge
  rw [e] at this ⊢
  nlinarith
theorem _root_.AbcNumberFields.Lifts.ev_slope : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, 0 ≤ (1 + 3 / √s.t) * lo s.eta s.lam * wd s.eta ∧
    (1 + 3 / √s.t) * lo s.eta s.lam * wd s.eta ≤ s.lam := by
  filter_upwards [AbcNumberFields.Lifts.eventually_window₂,
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s h ht hl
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
end Ga
end AbcFoundations.JetTheory.Double
