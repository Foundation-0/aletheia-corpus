module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def coverOverHypersurface (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, evalPair (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def columnValue [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def NonMemberNormVanishes : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.coords x) N = 0

def HypersurfaceCoverColumnRelations : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ coverOverHypersurface coord E N, x i₀ ≠ p i₀ → eval (columnValue b p i₀ x) R = 0

def FibreAvoidsOfColumnRelations : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (columnValue b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (linearCoord a j) = eval p (linearCoord a j)) →
      x = p

def FiniteOverHypersurfaceFibreAvoids : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ coverOverHypersurface coord E N,
      (∀ j, eval x (linearCoord a j) = eval p (linearCoord a j)) → x = p

def FiniteOverHypersurfaceFibreAvoidsOf : Prop :=
  FibreAvoidsOfColumnRelations → HypersurfaceCoverColumnRelations →
    FiniteOverHypersurfaceFibreAvoids

def GenericFibreAvoidsOf : Prop :=
  NonMemberNormVanishes → FiniteOverHypersurfaceFibreAvoids → GenericFibreAvoids

end AbcNumberFields.ThetaHeights
