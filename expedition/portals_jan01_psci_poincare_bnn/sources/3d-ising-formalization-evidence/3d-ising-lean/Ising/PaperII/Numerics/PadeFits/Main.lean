import Ising.PaperII.Results.Definitions.FitFamilies
import Ising.PaperII.Numerics.Estimates.Pade
import Ising.PaperII.Numerics.PadeFits.Group01
import Ising.PaperII.Numerics.PadeFits.Group02
import Ising.PaperII.Numerics.PadeFits.Group03
import Ising.PaperII.Numerics.PadeFits.Group04
import Ising.PaperII.Numerics.PadeFits.Group05
import Ising.PaperII.Numerics.PadeFits.Group06
/-!
# Paper II, appendix D.2: the hyperscaling range over the reported Padé fits (C77)

The statement is word for word the challenge theorem of `IsingGaloisPressure/Challenge.lean`.

Proof: the kernel checks of `P2CHNumRangeYG01` to `P2CHNumRangeYG06` give every reported fit an
approximant with `0.084215 ≤ α ≤ 0.11597`; all Padé pairs of a fit have the same value, so each fit
has exactly one estimate. The two end point fits of C62 (`chNP_aux_range_low`,
`chNP_aux_range_high`) are reported fits, with estimates rounding to `0.08422` and `0.11597`; so the
least estimate lies in `[0.084215, 0.084225)` and the greatest in `[0.115965, 0.11597]`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- A fit with an approximant at `w = 1` has an estimate `α = 2 - P(1)/Q(1)` (the same for all
its Padé pairs). -/
lemma chRY_aux_exists_alpha {f : ℚ⟦X⟧} {L M : ℕ} {B : ℝ → Prop} (h : PadeAtOne f L M B) :
    ∃ α : ℝ, PadeAtOne f L M fun t ↦ α = 2 - t := by
  obtain ⟨⟨P, Q, hPQ, hQ⟩, -⟩ := h
  refine ⟨2 - ((P.eval 1 / Q.eval 1 : ℚ) : ℝ), ⟨P, Q, hPQ, hQ⟩, fun P' Q' h' hQ' ↦ ?_⟩
  rw [chNP_aux_pade_value_unique h' hPQ hQ' hQ]

/-- The property of the approximant of a fit holds at `2 - α` for its estimate `α`. -/
lemma chRY_aux_prop_alpha {f : ℚ⟦X⟧} {L M : ℕ} {B : ℝ → Prop} {α : ℝ} (h : PadeAtOne f L M B)
    (hα : PadeAtOne f L M fun t ↦ α = 2 - t) : B (2 - α) := by
  obtain ⟨⟨P, Q, hPQ, hQ⟩, h2⟩ := h
  rw [hα.2 P Q hPQ hQ, sub_sub_cancel]
  exact h2 P Q hPQ hQ

/-- Every reported fit has an approximant at `w = 1` with `0.084215 ≤ α ≤ 0.11597`. -/
lemma chRY_aux_all_fits : ∀ p ∈ yFits, PadeAtOne p.series p.L p.M
    (fun t ↦ (chRY_aux_lo : ℝ) ≤ 2 - t ∧ 2 - t ≤ (chRY_aux_hi : ℝ)) := by
  have e : yFitGroups = chRY_aux_groups01 ++ chRY_aux_groups02 ++ chRY_aux_groups03 ++
      chRY_aux_groups04 ++ chRY_aux_groups05 ++ chRY_aux_groups06 := rfl
  have hG : ∀ g ∈ yFitGroups, chRY_aux_GroupOK g := by
    intro g hg
    rw [e] at hg
    simp only [List.mem_append] at hg
    rcases hg with ((((h | h) | h) | h) | h) | h
    exacts [chRY_aux_chunk01 g h, chRY_aux_chunk02 g h, chRY_aux_chunk03 g h,
      chRY_aux_chunk04 g h, chRY_aux_chunk05 g h, chRY_aux_chunk06 g h]
  intro p hp
  rw [yFits, List.mem_flatMap] at hp
  obtain ⟨g, hg, hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨o, ho, rfl⟩ := hp
  exact hG g hg o ho

/-- The low end point fit of C62 (higher `K_c`, `a = 1.35`, `θ = 0.45`, `[17/14]`) is reported. -/
lemma chRY_aux_mem_low : (⟨true, 1.35, 0.45, -1⟩ : YFit) ∈ yFits := by
  rw [yFits, List.mem_flatMap]
  exact ⟨(true, 1.35, 0.45, [-1]), by decide +kernel,
    List.mem_map.2 ⟨-1, List.mem_singleton_self _, rfl⟩⟩

/-- The high end point fit of C62 (selected `K_c`, `a = 0.7`, `θ = 1`, `[18/13]`) is reported. -/
lemma chRY_aux_mem_high : (⟨false, 0.7, 1, -2⟩ : YFit) ∈ yFits := by
  rw [yFits, List.mem_flatMap]
  exact ⟨(false, 0.7, 1, [-2]), by decide +kernel,
    List.mem_map.2 ⟨-2, List.mem_singleton_self _, rfl⟩⟩

/-- **C77 (appendix D.2, the range `[0.08422, 0.11597]` over the reported Padé fits;
conditional).** The fits reported in ref. [DataSet] are 291; the higher value of `tanh K_c` is the
D.1 estimate with `(δ, w) = (1.00, 5)` to thirteen digits; every reported fit has an estimate
`α = 2 - P(1)/Q(1)`; and the least and the greatest estimate round to `0.08422` and `0.11597`.
Conditional as C62: with `tanh K_c` to ten digits the low end rounds to `0.08421`. -/
theorem hyperscaling_range :
    yFits.length = 291 ∧ RoundsTo (tanhKcEst 1.00 5) 2180978293792 13 ∧
      (∀ p ∈ yFits, ∃ α, PadeAtOne p.series p.L p.M fun t ↦ α = 2 - t) ∧
      RoundsTo (sInf yExponents) 8422 5 ∧ RoundsTo (sSup yExponents) 11597 5 := by
  have hall := chRY_aux_all_fits
  -- every estimate lies in `[0.084215, 0.11597]`
  have hbd : ∀ α ∈ yExponents, (84215 / 10 ^ 6 : ℝ) ≤ α ∧ α ≤ 11597 / 10 ^ 5 := by
    rintro α ⟨p, hp, hα⟩
    have h := chRY_aux_prop_alpha (hall p hp) hα
    simp only [sub_sub_cancel, chRY_aux_lo, chRY_aux_hi] at h
    push_cast at h
    exact h
  -- the low end point fit
  have hlowP : PadeAtOne (YFit.series ⟨true, 1.35, 0.45, -1⟩) (YFit.L ⟨true, 1.35, 0.45, -1⟩)
      (YFit.M ⟨true, 1.35, 0.45, -1⟩) (fun t ↦ RoundsTo (2 - t) 8422 5) := chNP_aux_range_low
  obtain ⟨αlo, hαlo⟩ := chRY_aux_exists_alpha hlowP
  have hRlo := chRY_aux_prop_alpha hlowP hαlo
  simp only [sub_sub_cancel] at hRlo
  have hmemlo : αlo ∈ yExponents := ⟨_, chRY_aux_mem_low, hαlo⟩
  -- the high end point fit
  have hhighP : PadeAtOne (YFit.series ⟨false, 0.7, 1, -2⟩) (YFit.L ⟨false, 0.7, 1, -2⟩)
      (YFit.M ⟨false, 0.7, 1, -2⟩) (fun t ↦ RoundsTo (2 - t) 11597 5) := chNP_aux_range_high
  obtain ⟨αhi, hαhi⟩ := chRY_aux_exists_alpha hhighP
  have hRhi := chRY_aux_prop_alpha hhighP hαhi
  simp only [sub_sub_cancel] at hRhi
  have hmemhi : αhi ∈ yExponents := ⟨_, chRY_aux_mem_high, hαhi⟩
  have hne : yExponents.Nonempty := ⟨αlo, hmemlo⟩
  have hbb : BddBelow yExponents := ⟨_, fun α hα ↦ (hbd α hα).1⟩
  have hba : BddAbove yExponents := ⟨_, fun α hα ↦ (hbd α hα).2⟩
  have h1 := le_csInf hne fun α hα ↦ (hbd α hα).1
  have h2 := csInf_le hbb hmemlo
  have h3 := le_csSup hba hmemhi
  have h4 := csSup_le hne fun α hα ↦ (hbd α hα).2
  refine ⟨by decide +kernel, chNP_aux_tanhKc_round, fun p hp ↦ chRY_aux_exists_alpha (hall p hp),
    ?_, ?_⟩
  · unfold RoundsTo at hRlo ⊢
    push_cast at hRlo ⊢
    constructor <;> linarith [hRlo.2]
  · unfold RoundsTo at hRhi ⊢
    push_cast at hRhi ⊢
    constructor <;> linarith [hRhi.1]

end IsingGalois
