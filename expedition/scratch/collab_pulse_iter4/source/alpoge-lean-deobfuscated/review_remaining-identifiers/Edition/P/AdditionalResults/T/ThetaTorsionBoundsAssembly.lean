/- Reading edition
Combines analytic coordinates, valuation, eta and uniform general-type hypotheses to prove
the stated theta torsion and closed subgroup bounds.
-/

import P.AdditionalResults.P.PrimeValuationsAndPolynomialDegreeBounds
import P.AdditionalResults.A.AdaptedBasesAndDiscreteValuations

set_option autoImplicit false
namespace UniformBounds2.AdaptedBasisBounds
open MvPolynomial

theorem fin (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (level2 : UniformBounds2.uniformGeneralTypeBound) : UniformBounds2.TaggedSpanBound := by
  intro Ω R _ _ _ _ _ κ _ _ y D f
  refine exists_denominator_tagged_index_span (fun O i t o q z p => ?_) hDualDerivations hAdaptedBasisProps eta level2 f
  have p' : O.valuation (Function.update y i t i) < 1 := by rwa [Function.update_self]
  have q' : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i t) P) = 1 := fun P n v => by
    refine Eq.trans (congrArg _ ?_) (q P n v)
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl
  refine ⟨(algebraicIndependent_of_valuation_lt_one (O := O) (i := i) (fun c => ?_) (fun j => ?_) (by rwa [Function.update_self]) p' fun P n => ?_).isTranscendenceBasis_of_trdeg_le_of_finite
    f.tb.cardinalMk_eq_trdeg.ge, p', q'⟩
  · have h := o (C c)
    rwa [aeval_C, O.valuation_le_one_iff] at h
  · by_cases n : j = i
    · rw [n]
      exact (O.valuation_le_one_iff _).1 p'.le
    · have h := o (X j)
      rw [Function.update_of_ne n]
      rwa [aeval_X, O.valuation_le_one_iff] at h
  · have h := q' (rename Subtype.val P) (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
      exact j.2 e
    rwa [aeval_rename] at h

end UniformBounds2.AdaptedBasisBounds
