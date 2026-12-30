import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.Foundations.JetTheory.FiniteVariables.Entropy

open MeasureTheory
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

theorem hatHLe : HatHLe := by
  intro σ _ _ q _ Z E E' p p' hE hE' hpp α
  have h1 : JetTheory.Loc (E α) := JetTheory.Loc.comp hE.1.1 (fun v => v α)
  have h2 : JetTheory.Loc (E' α) := JetTheory.Loc.comp hE'.1.1 (fun v => v α)
  have hloc : JetTheory.Loc (fun ω => E α ω - E' α ω) := (h1.pair h2).comp (fun x => x.1 - x.2)
  have fano := JetTheory.H_le_fano hloc 0
  rw [ZMod.card] at fano
  set r := JetTheory.pr (fun ω => E α ω - E' α ω ≠ 0) with hr_def
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ JetTheory.UniformNameMeasure.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ JetTheory.pr (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          JetTheory.pr (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hE'.2
  have hbin : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have hlog : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr hlog
  linarith

end AbcNumberFields.E.Var
