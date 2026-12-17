/- Reading edition
Restates the restricted stabilizer degree bound and the small-boundary auxiliary
polynomial bound with their exponent constants quantified through a structured
exponent-vector framework over degree blocks.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix Complex MvPolynomial
open Transfer4 (queryKey Lower2 Eqv)
open W (reindexRat AdmissibleExtension isIrreducibleDatum CoordinateRankEmbedding IsBoundedAlgebraic HasBoundedRepresentative)
open SubdataAndModularForms (hasBoundedRepresentationData hMem8)
open E (ComplexSubfield IsConjugateAtLevel RationalSlTwoFrame ColumnTransferFromRankEmbeddings)
open LinearGroup (SpannedByBounded)
variable (S : Scheme2)
def RestrictedStabilizerBoundQuantified : Prop := ∀ D, hasBoundedRepresentationData D → PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ y U (B M : ℕ), D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → leftKer D (D.level2 M) U y ((B + M + 2) ^ c)
def SmallBoundaryBoundQuantified : Prop := ∀ D, hasBoundedRepresentationData D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.hFinMod V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B' → D.Hom D δ → Lower2 N δ → leftKer D (D.level2 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, IsBoundedAlgebraic X (P.coeff μ)) ∧ ∀ x ∈ D.subspaceSlice V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (reindexRat δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (Siegel2.F.embed2 ((S.C D).θ 3) i₀ x)
      (Siegel2.F.embed2 ((S.C D).θ 3) i₁ (reindexRat δ x))) (q i)) P = 0
end PureShimura2.GeometricPointStabilizers
