import AbcConjecture.NumberFields.CurveHeightBound.ComputableStatement

namespace AbcNumberFields.D

theorem curveBoundEff_of {B integralCoordDegreeBound : ℕ → ℕ} {cD : ℕ → ℕ → ℕ → ℕ} (hE : CurveHeightConstComputable) (cB : Computable B)
    (cO : Computable integralCoordDegreeBound) (cc : Computable fun q : ℕ × ℕ × ℕ => cD q.1 q.2.1 q.2.2) (hB : CalcWith B)
    (hO : CalcOOf integralCoordDegreeBound) (hF : FieldD cD) (hA : AlgOne) (hP : ConjugateProductNonvanishing) : CurveBoundEff :=
  ⟨CurveBoundConstant B integralCoordDegreeBound cD, hE B integralCoordDegreeBound cD cB cO cc, curveBoundAt_of hB hO hF hA hP⟩

end AbcNumberFields.D
