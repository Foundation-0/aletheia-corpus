import AbcConjecture.NumberFields.CurveHeightBound.Assembly

namespace AbcNumberFields.D

def CurveHeightConstComputable : Prop :=
  ∀ (B integralCoordDegreeBound : ℕ → ℕ) (cD : ℕ → ℕ → ℕ → ℕ), Computable B → Computable integralCoordDegreeBound →
    Computable (fun q : ℕ × ℕ × ℕ => cD q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => CurveBoundConstant B integralCoordDegreeBound cD q.1 q.2.1 q.2.2)

end AbcNumberFields.D
