import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary

theorem dictionaryWithIntegerConstants_of_parts (h₁ : NumericGlue) (h₂ : FrameReduce) (h₃ : UnitFrameCoreReduction) (h₄ : SituationsExistOf)
    (h₅ : ZeroAtoms) (h₆ : MovedValue) (h₇ : LetterPairs) (h₈ : HeadOfCharacters) (h₉ : ModuleOfBlocks)
    (h₁₀ : MovedLength) (h₁₁ : PreimageExists) : DictionaryWithIntegerConstants :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
