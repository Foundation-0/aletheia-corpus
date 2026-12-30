module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.Statements.Assembly
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height MvPolynomial

def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def LangStarkDiscSized (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ AbcNumberFields.V.EffectiveHeightInequalities.Bounded (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def HallLangStarkSized (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ AbcNumberFields.V.EffectiveHeightInequalities.Bounded (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def affineSize (g : ℕ) : ℕ := g * (g + 3)

def normSize (g : ℕ) : ℕ := 108 * g + 3

def discSized (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, normSize (E d (braidIndex m))

def langStarkExceptionalSize (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  discSized (fun d n => affineSize (E 5 d n)) m

def hallLangStarkExceptionalSize (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := langStarkExceptionalSize E (2 * m + 1)

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
