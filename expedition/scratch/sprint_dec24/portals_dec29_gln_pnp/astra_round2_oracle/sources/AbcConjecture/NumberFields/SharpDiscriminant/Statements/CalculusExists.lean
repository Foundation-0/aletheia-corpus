module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core
open AbcNumberFields

def CalcEx : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, Calc ι κ φ n s k J₀ Q

theorem calcEx_of {szC : ℕ → ℕ} (hM : Machine) (hC : CalcOf szC) : CalcEx := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6
  obtain ⟨J₀, Q, hH⟩ := exists_holds hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end AbcNumberFields.SharpDiscriminant.Core
