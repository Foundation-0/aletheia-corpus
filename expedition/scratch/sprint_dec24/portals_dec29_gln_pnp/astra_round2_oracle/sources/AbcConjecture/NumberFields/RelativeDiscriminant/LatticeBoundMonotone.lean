import AbcConjecture.NumberFields.RelativeDiscriminant.Descent

namespace AbcNumberFields.Relative

theorem gainMono : GainMono := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C hdet => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hdet).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hdet).2 w fun a l => hw a (f l)

end AbcNumberFields.Relative
