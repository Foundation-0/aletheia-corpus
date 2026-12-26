/- Reading edition
Converts a descended height witness into size-tracked bounds on the scalar, its inverse,
denominators, span membership level, and commuting conjugate matrices.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.SpecialPoints.R.RationalMatrixHeightBoundsPart2
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.W.CongruenceCountingBounds
open Matrix PureShimura2 PureShimura2.L PureShimura2.ModularFunctionBounds.SameWeightHeightLe Submodule PureShimuraBounds2.WeightedTensor
open PureShimura2.W (boundedIntegralGeneratorData isIrreducibleDatum AdmissibleExtension hasBoundedDenominator)
abbrev descentDataBound (D H : Datum2) (t : SquareMatrix D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : KernelTestBounds := (Condition D).conj2 ((Condition t).conj2 ((Condition H).conj2 (Condition φ)))
variable [Sc] {D H : Datum2} {t : SquareMatrix D.n ℚ} {φ ψ} {z : Vec2 D.n ℝ} {q : ℚ}
theorem bounds_of_descended_height_witness (Y : EmbeddingData D H t φ ψ z q) (tt : t * t = 1) (s₀ : isIrreducibleDatum D) : (FieldInequalityAt (descentDataBound D H t φ) (Condition q) 1 ∧ FieldInequalityAt (descentDataBound D H t φ) (Condition q⁻¹) 1) ∧
    (ExponentVector (descentDataBound D H t φ) 2 Condition fun M : ℕ => hasBoundedDenominator M φ) ∧ (ExponentVector (descentDataBound D H t φ) 7 Condition fun R : ℕ => z ∈ span ℝ (ModularFunctionBounds.SameWeightHeightLe.scaledOrbitSet D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ boundedIntegralGeneratorData D, ω * u = u * ω) → ExponentVector (descentDataBound D H t φ) 12 Condition fun c : ℕ => ∀ D' ι N X, AdmissibleExtension D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ boundedIntegralGeneratorData D', ω * t' = t' * ω) ∧ hasBoundedDenominator ((N + 2) ^ c) t' := by
  have k := fun R (s : (descentDataBound D H t φ).p R) => CoordPolynomial.bounds_of_descended_height_witness (datum_bound_iff.1 s.1).1 K.everyAtom.algebraic_height_properties K.everyAtom.bounded_integral_kernel Y tt (datum_bound_iff.1 s.1).2.1 (datum_bound_iff.1 s.2.2.1).2.1
    (matrix_bound_iff_entries_height.1 s.2.1) (matrix_bound_iff_entries_height.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (WeightedTensor.aLeM 1 R), (k R s).1.2.2.1.trans (WeightedTensor.aLeM 1 R)⟩⟩,
    ⟨fun R s => (Condition q⁻¹).mono (rat_bound_of_polynomial_bound (AlgebraicHeight.bounded_inv (k R s).1.1)) (WeightedTensor.aLeM 1 R)⟩⟩,
    .of_dist_le2 (exists_denom_bound φ) fun R s => ⟨_, WeightedTensor.aLeM 2 R, (k R s).2.2.1.2.1⟩, .of_dist_le2 Y.xs2 fun R s => ⟨_, WeightedTensor.aLeM 7 R, (k R s).2.2.2⟩,
    fun u e c => .of_dist_le2 (ModularFunctionBounds.GaloisTransferData.ext s₀ c) fun R s => (CoordPolynomial.exists_bounded_commuting_extension (datum_bound_iff.1 s.1).1 s₀ (datum_bound_iff.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (WeightedTensor.aLeM 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end PureShimuraBounds2.W.CongruenceCountingBounds
