module
public import AbcConjecture.NumberFields.HallLangStark.Statements.Assembly
public import AbcConjecture.NumberFields.UniformBoundedness.ExplicitConstants.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def LangStarkDiscWith (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def HallLangStarkWith (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def braidIndex (m : ℕ) : ℕ := 151200 * m + 302399

def discExceptionalWeight (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (braidIndex m)

def discConst (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (braidIndex m) + d ^ 3 + d ^ 2)))

def langStarkExceptionalWeight (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := discExceptionalWeight (fun d n => 4 * E 5 d n) m

def langStarkConst (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := discConst (C 5) m

def hallLangStarkExceptionalWeight (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := langStarkExceptionalWeight E (2 * m + 1)

def hallLangStarkConst (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * langStarkConst C (2 * m + 1) ^ 2

end AbcNumberFields.LangStark.HallLangStarkExplicit
