/- Reading edition
Identifies the step of the generic fiber at a real parameter with the image of a saturated
filtration piece under the row evaluation matrix at the corresponding integer index.
-/

module
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.EnergyEstimates.AuxSum
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

theorem generic_fiber_step_eq_graded_image {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) {q : K × K}
    (hq : q ≠ 0) (j : ℕ) :
    (D.supportFiltration.eval2 q).step ((D.degree2 : ℝ) - j) = (D.shiftPreimageFamily (j + 1) (j + 1)).map (LocalModels.evalRow q (j + 1)) := by
  have hidx : D.stepIndex ((D.degree2 : ℝ) - j) = j + 1 := by
    unfold LocalModels.Data2.stepIndex
    have hc : ⌈((D.degree2 : ℝ) - (j : ℝ))⌉ = (D.degree2 : ℤ) - j := by
      rw [show ((D.degree2 : ℝ) - (j : ℝ)) = (((D.degree2 : ℤ) - j : ℤ) : ℝ) by push_cast; ring]
      exact Int.ceil_intCast _
    rw [hc]
    omega
  change (D.generatedFamily (D.stepIndex ((D.degree2 : ℝ) - j))).eval2 q = _
  rw [D.eval_generatedFamily_eq_diagonal _ hq, hidx]

end ZeroEstimates.Field.EnergyEstimates.AuxSum
