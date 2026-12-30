module

public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.NumberFields.Effective.NumericalConstants.Twist
public import AbcConjecture.NumberFields.Effective.NumericalConstants.Remainder

@[expose] public section

noncomputable section
namespace AbcNumberFields.E.Numerals
open AbcFoundations

theorem heightLaws_ge {A : Arith} (d : Degree A) {C : ℝ} (hP : (3 + 4 * √normalM4) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.HeightLaws C :=
  ⟨by linarith, partyHeightBound_of_le d hP, boxLaw_ge d (by linarith), twistGainLaw_ge d (by linarith),
    fiberHeightLaw_ge d (by linarith), twistedFiberLaw_ge d (by linarith), goodReductionLaw_ge d (by linarith),
    nodeLaw_ge d hC, contactLaw_ge d (by linarith), abcPointLaw_ge d (by linarith)⟩

end AbcNumberFields.E.Numerals
