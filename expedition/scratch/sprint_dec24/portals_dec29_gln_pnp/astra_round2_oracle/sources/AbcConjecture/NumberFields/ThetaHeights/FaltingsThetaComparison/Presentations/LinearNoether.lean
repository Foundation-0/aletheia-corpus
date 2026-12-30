module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPresentation

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {ι : Type}

def leadingFormCone (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def IsIntegralCoord (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, evalPair E (fun j => eval x (coord j)) (x i) = 0

def LinearFiniteOfConeKernel : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ leadingFormCone P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      IsIntegralCoord P (linearCoord a)

def ConeKernelGeneric : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ leadingFormCone P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def CoordIndependentOfIntegral : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.IsPresentation P h → IsIntegralCoord P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def GenericLinearNoetherOf : Prop :=
  LinearFiniteOfConeKernel → ConeKernelGeneric → CoordIndependentOfIntegral → GenericLinearNoether

end AbcNumberFields.ThetaHeights
