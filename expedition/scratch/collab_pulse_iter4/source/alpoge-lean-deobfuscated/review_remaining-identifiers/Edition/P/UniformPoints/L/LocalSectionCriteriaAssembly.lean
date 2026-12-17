/- Reading edition
Uses finitely many valuation tests and a control assignment attaining the bound to produce
a valuation ring O with μ O = 0, an adapted basis and a witness for the height bound.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.U.UniformizerTwistsAndLocalSections
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.Construction24.C

theorem zero_weight_valuation_witness_of_tests (hAdaptedBasis6 : UniformBounds2.adaptedBasisProperties) (hJacobianBound : UniformBounds2.localJacobianBoundProperties) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (level2 : UniformBounds2.uniformGeneralTypeBound) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (exists_graded_membership_tests : UniformPoints2.C.SufficientValuationTests) (place_statement_of_inputs : UniformPoints2.C.ValuationIsolationAndFiniteness) : UniformPoints2.C.ZeroWeightValuationWitness := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T hPull hb ⟨relativeMass, y, g, tb, hRegular, hg⟩ ⟨j, tr⟩ hT
  have rr := (weighted_section_properties k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := exists_graded_membership_tests k K fg σ z D f ι b μ w hPull hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, hIterLe, hIterAck, hAckSix, a7⟩ := exists_control_assignment_attaining_bound f hAdaptedBasis6 hJacobianBound (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ hPull.choose_spec (fun Φ => hundred_le_lam f control_assignment_properties_proof level2 relativeMass tb hRegular fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (UniformPoints2.C.weightedSections D μ) (fun m => (rr m).2.1 hPull) (fun m g => ((rr m).1 g).1) pu (UniformPoints2.C.UniqueAdaptedPlace k)
    fun O u i T v p s => ((place_statement_of_inputs k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, hIterLe, hIterAck, hAckSix _, a7⟩
end UniformPoints2.Construction24.C
