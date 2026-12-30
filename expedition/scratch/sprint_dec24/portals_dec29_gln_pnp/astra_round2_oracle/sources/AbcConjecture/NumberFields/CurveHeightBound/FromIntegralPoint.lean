import AbcConjecture.NumberFields.CurveHeightBound.OneConjugateAlgebra
import AbcConjecture.NumberFields.CurveHeightBound.FieldReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantHomogeneous
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.HomogeneousRepresentative
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantGcdReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IrreducibilityReduction
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.BoxPolynomials
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RuppertSylvesterSizes
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IntegralModelExists
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProductOverConjugates
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ComputableBound
import AbcConjecture.NumberFields.CurveHeightBound.ComputableConstants
import AbcConjecture.NumberFields.CurveHeightBound.AlternativeStatement
import AbcConjecture.NumberFields.Effective.Main
import AbcConjecture.NumberFields.Effective.Bounds.ComputableCalculus
import AbcConjecture.NumberFields.Effective.Bounds.ComputableBounds

namespace AbcNumberFields.D
open E

theorem algOne : AlgOne := algOne_of_homogeneousRep (homogeneous_rep_of weight_laws res_isHomogeneous)

def fieldConstOfPointConst (cq : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fieldConst (integralModelConst (modelConst resultantSizeConst) cq) (dataConst (gcdConst resultantSizeConst) irrConst)
    (pointConst resultantSizeConst)

theorem fieldD_of_point {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) : FieldD (fieldConstOfPointConst cq) :=
  fieldD_of_stages (modelStage resultant_size_bound) hq (fun h2 hr hs => gcdReduction_of h2 hr hs)
    (irrReduction_of irrBox irrSize rank_reduction kernel_char_zero weight_of_factor)

def A0D (cq : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := CurveBoundConstant B0 integralCoordDegreeBound (fieldConstOfPointConst cq)

theorem curveBoundAt_of_point {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) : CurveBoundAt (A0D cq) :=
  curveBoundAt_of calcWith_B0 calcOOf_integralCoordDegreeBound (fieldD_of_point hq) algOne prod_conjugates_mem_firstStage

theorem curveBound_of_point {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) : CurveBound :=
  fun a N d => ⟨_, curveBoundAt_of_point hq a N d⟩

theorem computable_B0 : Computable B0 :=
  Bounds.compCalcF_closed.2 _ _ EffectiveCorrespondence.compF Bounds.compCalcF_closed.1

def CompFieldConst : Prop := ∀ cq : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => cq q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => fieldConstOfPointConst cq q.1 q.2.1 q.2.2)

theorem curveBoundEff_of_point {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) (hc : CompFieldConst)
    (cq' : Computable (fun q : ℕ × ℕ × ℕ => cq q.1 q.2.1 q.2.2)) : CurveBoundEff :=
  curveBoundEff_of curveHeightConstComputable_holds computable_B0 (Bounds.compSzO Bounds.compPow Bounds.compClosure) (hc cq cq') calcWith_B0
    calcOOf_integralCoordDegreeBound (fieldD_of_point hq) algOne prod_conjugates_mem_firstStage

theorem curveHeightBound_uniform_of_pointStage {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) : HypD.CurveUnif :=
  HypD.curveUnif_of (curveBound_of_point hq)

theorem curveHeightBound_effective_of_pointStage {cq : ℕ → ℕ → ℕ → ℕ} (hq : PointStage cq) (hc : CompFieldConst)
    (cq' : Computable (fun q : ℕ × ℕ × ℕ => cq q.1 q.2.1 q.2.2)) : HypD.CurveEff :=
  HypD.curveEff_of (curveBoundEff_of_point hq hc cq')

end AbcNumberFields.D
