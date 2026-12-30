import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantMap
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantSize
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RankReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.KernelCharZero
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DataReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IntegralModel
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.PointReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.HeightInequalities
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WeightOfFactor

namespace AbcNumberFields.D

theorem fieldD_of_stages {cm cq cg ci : ℕ → ℕ → ℕ → ℕ} (hm : ModelStage cm) (hq : PointStage cq)
    (hg : RankReduction → ResMap → ResSz resultantSizeConst → GcdReduction cg) (hi : IrrReduction ci) :
    FieldD (fieldConst (integralModelConst cm cq) (dataConst cg ci) (pointConst resultantSizeConst)) :=
  fieldD_of (hm := hm) (hq := hq) (hr := resultant_map_of_monic) (hs := resultant_size_bound)
    (h1' := fun hm hq => integralModel_of hm hq) (h2 := rank_reduction) (hk := kernel_char_zero)
    (hg := hg) (hw := weight_of_factor) (hi := fun _ _ _ _ _ => hi)
    (h3' := fun hg hi => dataReduction_of hg hi) (h4 := heightNumbers _ _ _)
    (h5' := fun hr hs => pointReduction_of hr hs)

end AbcNumberFields.D
