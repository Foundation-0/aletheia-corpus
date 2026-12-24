/- Reading edition
Formulates large-prime reduction and injectivity conditions, bounds section dimension
increases and fiber distances, and identifies reduced fibers with perfect-field
filtrations.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

def LargePrimeReductionAndInjectivity : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (π : A.pairConsistencyIndicator),
    2 * H < (π.1 : ℕ) → (∃ E' : LocalModels.Data2 (A.A₀.res π.1).M k, C.E.IsReduction π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def SectionDimensionDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (P : Nat.Primes) (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P))
    (E' : (A.CoordPolynomial →+* ResidueClosureWittVectors P) → LocalModels.Data2 (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.IsReduction ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FiniteRankModel.size2 (E.sectionSubmodule e) ≤ FiniteRankModel.size2 ((E' τ).sectionSubmodule e)) ∧
    ∑ τ ∈ s, (FiniteRankModel.size2 ((E' τ).sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) ≤
      A.dim * (A.B.localMapDefect P (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e))
        ((⊤ : A.M.Sub (Fin e)).blockSum (SupportReduction.lam E.z E.R))).toReal

def GenericFiberReductionDistanceBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (π : A.pairConsistencyIndicator) (E' : LocalModels.Data2 (A.A₀.res π.1).M k) (s : A.CoordPolynomial), E.IsReduction π E' →
    E'.IsAdapted (Pair.upper_companion π s, 1) →
    dist (A.restrictValue π (E.eval2 ((s : A.F), 1))) (E'.eval2 (Pair.upper_companion π s, 1)) ^ 2 ≤
      4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 ((E'.sectionSubmodule (j + 1))) - FiniteRankModel.size2 (E.sectionSubmodule (j + 1)))

def PerfectFiltrationReducedFiberIdentity : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (π : A.pairConsistencyIndicator)
    (E' : LocalModels.Data2 (A.A₀.res π.1).M k) (s : A.CoordPolynomial), C.E.IsReduction π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.IsAdapted (Pair.upper_companion π s, 1) →
    perfectFieldFiltration π.1 (fun v => residueProjectivePoint (N v : ZMod π.1)) (fun v => A.restrictValue π (z v)) (wittResiduePoint (π.2 s)) =
      E'.eval2 (Pair.upper_companion π s, 1)

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
