/- Reading edition
Defines the statement that theta coordinates on the domain are generically finite and that
suitable automorphic quotients are ratios of homogeneous polynomials in them with bounded
weights.
-/

import P.PureShimura.T.ThetaAlgebraicityStatements
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
namespace PureShimura2.SubdataAndModularForms.U
open W (isIrreducibleDatum AdmissibleExtension)
open MvPolynomial (eval) in
def thetaQuotientRationalityStatement : Prop := ∀ g, PureShimuraBounds2.WeightedTensor.BoundedEventuallyOnPositiveMultiples (PureShimuraBounds2.WeightedTensor.affineLineGrading 56) (PureShimuraBounds2.WeightedTensor.Condition g) fun M => ∀ (D : Datum2) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q →
  thetaChar D 1 τ p b 𝒥 → choices g M b → GradingRep D Γ Y → SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → let z := fun y => Siegel2.thetaConstantAtLevel (M * (3 * d)) (τ y)
  HasSmoothConeCharts D.X z (W.domainComplexDimension D) ∧ ∀ k f, coefficientSpace D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem thetaQuotientRationalityStatement.to_combined_input : thetaQuotientRationalityStatement  → thetaAlgebraicityStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance thetaQuotientRationalityStatement.coe : Coe (thetaQuotientRationalityStatement ) (thetaAlgebraicityStatement ) := ⟨thetaQuotientRationalityStatement.to_combined_input⟩
end PureShimura2.SubdataAndModularForms.U
