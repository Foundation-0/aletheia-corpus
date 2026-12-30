module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.SmoothPoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def linearCoord [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def coordFibre (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def CoordInjectiveNear (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def IsFiniteCoord (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (fun j => eval x (coord j)) (x i) = 0

def PresentationAtMaximalFibre : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), IsFiniteCoord P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ coordFibre P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (coordFibre P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (coordFibre P coord s).ncard ≤
        (coordFibre P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : GraphData ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.IsPresentation P h ∧
        eval (𝒢.coords p) 𝒢.disc ≠ 0

def FibreCountLocallyBounded : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), IsFiniteCoord P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ coordFibre P coord (fun j => eval p (coord j)), CoordInjectiveNear P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (coordFibre P coord s).ncard ≤
        (coordFibre P coord (fun j => eval p (coord j))).ncard

def ImmersionRankBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def GenericLinearNoether : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
      ∀ᵐ a : Fin d → ι → ℂ, IsFiniteCoord P (linearCoord a)

def GenericFibreAvoids : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ coordFibre P (linearCoord a) (fun j => eval p (linearCoord a j)), eval x g = 0 →
        x = p

def GenericFibreUnramified : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ coordFibre P (linearCoord a) (fun j => eval p (linearCoord a j)),
        q ≠ p → eval (𝒢.coords q) 𝒢.disc ≠ 0 → CoordInjectiveNear P (linearCoord a) q

def ImmersionCoordInjective : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, CoordInjectiveNear P (linearCoord a) (Φ w₀)

def GraphPresentationAtSmoothPointOf : Prop :=
  GraphPresentationExists → PresentationAtMaximalFibre → FibreCountLocallyBounded →
    ImmersionRankBound → GenericLinearNoether → GenericFibreAvoids → GenericFibreUnramified →
    ImmersionCoordInjective → GraphPresentationAtSmoothPoint

end AbcNumberFields.ThetaHeights
