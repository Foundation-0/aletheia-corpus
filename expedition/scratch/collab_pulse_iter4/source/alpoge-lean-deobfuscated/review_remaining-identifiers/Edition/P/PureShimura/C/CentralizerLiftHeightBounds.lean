/- Reading edition
Gives a polynomial denominator bound for lifting centralizing rational matrices along
inclusions of data, and proves an inverse height statement with fixed exponent.
-/

import P.PureShimura.D.DenominatorBoundCalculus
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.U.UniformDomainPairBounds
import P.PureShimura.U.UniformisationStatementVariants
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GaloisTransferData
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem centralizer_lift_height_bound (s₀ : isIrreducibleDatum D₀) {s : SquareMatrix D₀.n ℚ} (h : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * s = s * ω) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition D₀).conj2 (PureShimuraBounds2.WeightedTensor.Condition s)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D ι N X, AdmissibleExtension D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) ∧ hasBoundedDenominator ((N + 2) ^ c) t := .up (.ofA (ext s₀ h) fun R b z => PureShimuraBounds2.W.CoordPolynomial.exists_bounded_commuting_extension b s₀ (PureShimuraBounds2.WeightedTensor.datum_bound_iff.1 z.1).2.1 h (PureShimuraBounds2.WeightedTensor.EqualityExpansion.den b z.2))
theorem inverse_height_statement_holds : DomainTransitionExplicitStatement := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := denomBound_inv a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have hBPos : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (cast_isAutomorphism a).e), (cast_isAutomorphism a).h⟩, a.2.2.2⟩, basisChange_inv a, denomBound_mono i ?_,
    fun t => spreadGain_mono (spreadGain_transport a i t) ((Nat.le_mul_of_pos_right _ hBPos).trans l), fun t => mono27 (subFamily_transport a h i t) l,
    fun e j => ⟨fun t => by simpa using spreadGain_transport a j t, fun t => by simpa [e] using subFamily_transport a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end PureShimura2.ModularFunctionBounds.GaloisTransferData
