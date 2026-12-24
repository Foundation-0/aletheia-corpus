/- Reading edition
Combines ideal norm inequalities, controlled denominator clearing, bounded ideal
representations and infinite place estimates to obtain the lattice convolution reduction.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBoundsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
open ArithmeticCore.V.QuotientClosure NumberField Module StatementData
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def LogProductFormula : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def HeightAndFrameNormProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ x : F, ht x⁻¹ = ht x) ∧
  ∀ x : F, x ≠ 0 → ∀ v : InfinitePlace F, |Real.log (v x)| ≤ finrank ℚ F * ht x

def IdealNormFinitePlaceBound : Prop := ∀ (F φ : Type) [Field F] [NumberField F] [Finite φ] (I : Ideal (𝓞 F)) (x : φ → 𝓞 F),
  (∀ f, x f ∈ I ∧ x f ≠ 0) → ∀ b : FinitePlace F → φ,
    Real.log (Ideal.absNorm I) ≤ -∑ᶠ w : FinitePlace F, Real.log (w (x (b w) : F))

def FinitePlaceExcessBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)) (u : 𝓞 F), u ∈ I → u ≠ 0 →
  ∀ S : Set (FinitePlace F), (∀ w ∈ S, ∃ x ∈ I, w (x : F) = 1) →
    -∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) ≤
      integerLogHeight (Algebra.norm ℤ u) - Real.log (Ideal.absNorm I)

def DenominatorIdealExists : Prop := ∀ (F ζ : Type) [Field F] [NumberField F] [Fintype ζ] (z : ζ → F),
  ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (∀ x ∈ I, ∀ i, ∃ y : 𝓞 F, (y : F) = x * z i) ∧
    Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
    ∀ w : FinitePlace F, (∀ i, w (z i) ≤ 1) → ∃ x ∈ I, w (x : F) = 1

def PrescribedSizeDenominatorExists : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
    K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
      ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * onePlusLogAbsDiscriminant F

def SmallExcessDenominatorExists : Prop := ∀ (d : ℕ) (ζ : Type) [Fintype ζ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (z : ζ → F) (H : ℝ), onePlusLogAbsDiscriminant F ≤ H → (∀ i, ht (z i) ≤ H) →
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧ logHouse n ≤ K * H ∧
      -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤ K * onePlusLogAbsDiscriminant F

def ControlledIdealQuotient : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (H : ℝ), L₀ ≠ 0 → onePlusLogAbsDiscriminant F ≤ H → logHouse L₀ ≤ H →
    ∃ U M x : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ logHouse U ≤ K * H ∧ logHouse M ≤ K * onePlusLogAbsDiscriminant F ∧
      x ∈ Ideal.span (insert L₀ (Set.range L)) ∧ M * L₀ = U * x ∧
      integerLogHeight (Algebra.norm ℤ L₀) - Real.log (Ideal.absNorm (Ideal.span (insert L₀ (Set.range L)))) ≤
        integerLogHeight (Algebra.norm ℤ U) + K * onePlusLogAbsDiscriminant F

def BoundedIdealRepresentation : Prop := ∀ (d : ℕ) (φ : Type) [Fintype φ], ∃ K : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (L₀ : 𝓞 F) (L : φ → 𝓞 F) (x : 𝓞 F) (H : ℝ), L₀ ≠ 0 → onePlusLogAbsDiscriminant F ≤ H → logHouse L₀ ≤ H →
    (∀ f, logHouse (L f) ≤ H) → logHouse x ≤ H → x ∈ Ideal.span (insert L₀ (Set.range L)) →
    ∃ (g : φ → 𝓞 F) (μ : 𝓞 F), x = ∑ f, g f * L f + μ * L₀ ∧ (∀ f, logHouse (g f) ≤ K * H) ∧ logHouse μ ≤ K * H

def InfinitePlaceCombinationBound : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J T : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ), onePlusLogAbsDiscriminant F ≤ J → (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) → 0 ≤ T → T ≤ C * J →
    ∃ (n : φ → 𝓞 F) (w : φ → ζ → 𝓞 F) (y : φ → 𝓞 F) (ν ν' : ℝ),
      (∀ f, n f ≠ 0 ∧ logHouse (n f) ≤ ν ∧ ∀ i, (w f i : F) = n f * z f i ∧ logHouse (w f i) ≤ ν) ∧
      (∀ f, logHouse (y f) ≤ ν') ∧ T ≤ ν ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ ∑ f, (y f : F) * n f ^ A / β f ≠ 0 ∧
      d * (ν' + A * ν) ≤
        ∑ v : InfinitePlace F, v.mult * (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) +
          N * onePlusLogAbsDiscriminant F

def DenominatorIdealFromSmallHeight : Prop := SmallHeightExistence → DenominatorIdealExists
def SizedDenominatorFromIdeal : Prop := IdealLogApproximation → DenominatorIdealExists → PrescribedSizeDenominatorExists
def SmallExcessDenominatorReduction : Prop := HouseBoundsStatement → IdealLogApproximation → DenominatorIdealExists → FinitePlaceExcessBound → SmallExcessDenominatorExists
def IdealQuotientReduction : Prop := HouseBoundsStatement → IdealLogApproximation → ControlledIdealQuotient
def IdealRepresentationFromResidues : Prop := HouseBoundsStatement → smallResidueRepresentative → BoundedIdealRepresentation
def InfinitePlaceCombinationReduction : Prop := HouseBoundsStatement → IdealLogApproximation → HeightAndFrameNormProperties → PrescribedSizeDenominatorExists → InfinitePlaceCombinationBound
def LatticeConvolutionFromComponents : Prop := HouseBoundsStatement → SmallHeightExistence → HeightAndFrameNormProperties → LogProductFormula → IdealNormFinitePlaceBound →
  SmallExcessDenominatorExists → ControlledIdealQuotient → BoundedIdealRepresentation → InfinitePlaceCombinationBound → LatticeConvolution

theorem lattice_convolution_reduction (product : LogProductFormula) (absNorm : IdealNormFinitePlaceBound) (hCoprime23 : FinitePlaceExcessBound)
    (hHeightFrameNorm : HeightAndFrameNormProperties) (ideal : DenominatorIdealFromSmallHeight) (sized : SizedDenominatorFromIdeal)
    (coprime : SmallExcessDenominatorReduction) (quotient : IdealQuotientReduction) (reduce : IdealRepresentationFromResidues)
    (infinite : InfinitePlaceCombinationReduction) (parts : LatticeConvolutionFromComponents) : latticeConvolutionReduction := fun infiniteCase partsCase residue denominator =>
  parts infiniteCase denominator hHeightFrameNorm product absNorm (coprime infiniteCase partsCase (ideal denominator) hCoprime23)
    (quotient infiniteCase partsCase) (reduce infiniteCase residue)
    (infinite infiniteCase partsCase hHeightFrameNorm (sized partsCase (ideal denominator)))

end ArithmeticCore.ExtendedVars.Constants2.LatticeConvolution
