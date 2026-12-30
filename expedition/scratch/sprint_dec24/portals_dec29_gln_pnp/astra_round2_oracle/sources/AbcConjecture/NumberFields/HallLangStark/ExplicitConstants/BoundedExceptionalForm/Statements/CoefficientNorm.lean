module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height MvPolynomial

def CoeffNormAdd : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q

def CoeffNormMul : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q

def CoeffNormComponent : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), coeffNorm (homogeneousComponent n P) ≤ coeffNorm P

def CoeffNormBind : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, coeffNorm (f v) ≤ L) → coeffNorm (bind₁ f G) ≤ coeffNorm G * L ^ G.totalDegree

def CoeffNormBindOf : Prop := CoeffNormAdd → CoeffNormMul → CoeffNormBind

def BoundedProd : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, AbcNumberFields.V.EffectiveHeightInequalities.Bounded (g i) (f i)) →
      AbcNumberFields.V.EffectiveHeightInequalities.Bounded (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def BoundedProdOf : Prop := CoeffNormMul → BoundedProd

def EvalNormLe : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ coeffNorm P * R ^ P.totalDegree

def TorusCoeffBound : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def CoeffSumBound : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (coeffNorm P : ℝ) ≤ (M : ℝ) ^ n * V

def GridPoint : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
