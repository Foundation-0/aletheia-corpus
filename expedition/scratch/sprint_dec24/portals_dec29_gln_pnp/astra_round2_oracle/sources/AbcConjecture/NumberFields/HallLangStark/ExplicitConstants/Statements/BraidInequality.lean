module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def BraidAffineWith (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (pathProduct t) ≤ collisions (fivePoints t) +
          1 / ((n : ℝ) + 1) * crossRatioSum (fivePoints t) + log |(discr F : ℝ)| + (C d n : ℝ)

def BraidAffineWithOf : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitConstants.BraidWith E C → BraidAffineWith (fun d n => 4 * E 5 d n) (C 5)

end AbcNumberFields.LangStark.HallLangStarkExplicit
