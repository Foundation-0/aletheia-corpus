import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement

namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators

theorem blockOperators_of (h : BlockOperatorsOf) (h₁ : PlaneActsByMkU) (h₂ : JointOfPlanes) (h₃ : FrameAtPoint)
    (h₄ : ContConeSplit) (h₅ : MovedCone) : AbcNumberFields.DegreeFree.BlockOperators :=
  h h₁ h₂ h₃ h₄ h₅

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
