import PCurvature.Hull.Boxes.Main
import PCurvature.Hull.Lengths.Main
import PCurvature.Hull.Lucas.Main
import PCurvature.Hull.Infinity.Main

namespace PCurvatureTheory.Hull

theorem theoremK : TheoremK := theoremK_of_words fun F _ _ _ _ complex m σ _ _ _ _ 𝒰 top =>
  have ⟨_, _, lim, ratio⟩ := exists_ground 𝒰 top
  ⟨wordsOne F m σ 𝒰 top complex, wordsTwo F m σ 𝒰 top, wordsThree F m σ lim ratio⟩

theorem scales {F : Type} [Field F] [NumberField F] (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ] {ι : F →+* ℂ}
    (complex : ¬NumberField.ComplexEmbedding.IsReal ι) : Scales m σ ι := scales_of_words complex (wordsScales F m σ)

end PCurvatureTheory.Hull
