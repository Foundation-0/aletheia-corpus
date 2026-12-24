/- Reading edition
Proves that for nondegenerate inputs the norm of the saturated lift family is the same at
any two admissible coprime points avoiding the nodes.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PointIndependentCenteredNorms

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.PointIndependentNorms

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem saturated_lift_norm_indep_point {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt otherPt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hOtherPt : admissiblePoint ν otherPt) (t : ℝ≥0) (R : ℕ) (z : Fin k → StructuralData w Γ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) :
    norm2 ((averagedStructuralData hν pt t R z).Y X) = norm2 ((averagedStructuralData hν otherPt t R z).Y X) := by
  change norm2 (averagedFiberValue hν pt t R z X) = norm2 (averagedFiberValue hν otherPt t R z X)
  simp only [averagedFiberValue]
  rw [normOf_smul, normOf_smul, centered_fiber_norm_indep_point hν hCoeffBound15 hOtherPt t R z X]

end ZetaTheory.WeightedStepFiberCompatibility.PointIndependentNorms
