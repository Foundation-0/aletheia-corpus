/- Reading edition
Scale homogeneous polynomials in the theta coordinates and use density to
construct a generic theta point. Its zeroth coordinate is one, its entries
generate the field and its homogeneous relations are the theta relations.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.G.GenericPointsForThetaValues

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open MvPolynomial Filter ForGenericSequence

namespace GenericThetaPointExists

theorem aeval_mul_of_is_homogeneous7 {σ A : Type} [CommRing A] [Algebra AlgebraicNumbers3 A] {P : MvPolynomial σ AlgebraicNumbers3} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end GenericThetaPointExists

open GenericThetaPointExists in
public theorem theta_scaling_spec : thetaScalingStep := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (theta_generic_residual (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : isThetaGeneric M τ z := hz'
  have h0 : thetaSeries M τ (z ()) (zeroCharacteristic hM) ≠ 0 := hz.theta_ne_zero_at_point (hθ _).2 ()
  let F := IntermediateField.adjoin AlgebraicNumbers3 (Set.range (ForGenericSequence.thetaRatio2 hM τ (z ())))
  let x : ThetaCharacteristic g M → F := fun c => ⟨ForGenericSequence.thetaRatio2 hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d hHomog
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := AlgebraicNumbers3) (f := x) F.val) P
    have hScaleEq : (fun c => F.val (x c)) =
        fun c => (thetaSeries M τ (z ()) (zeroCharacteristic hM))⁻¹ * thetaSeries M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [hScaleEq, aeval_mul_of_is_homogeneous7 hHomog] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      mem_theta_relations_iff]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, ForGenericSequence.thetaCoordinates2] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, ForGenericSequence.thetaCoordinates2] using h) h'
    · intro h
      exact h (z ())

end ArithmeticCore.AbelianHeights2.Dual
