/- Reading edition
Combines imported inputs to deduce the main complex specialization statement.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.C.ComplexPointSpecialization

set_option autoImplicit false
namespace UniformPoints2.ComplexSpecialization
open MvPolynomial Set
theorem complex_specialization_main (smooth_charts_of_hyperbolic_log : UniformPoints2.existsSmoothAffineCharts) (tangent_coordinates_of_smoothness : UniformPoints2.smoothImpliesJacobianCriterion) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.irreducibleHasBoundedModel := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := exists_transcendence_basis_of_prime_relation ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, hxProp, t', hx⟩ := smooth_charts_of_hyperbolic_log ℂ K n s hs fg
  obtain ⟨D, coordForm, -⟩ := (hDualDerivations ℂ K fg (Fin n) s hs).1
  have tg := fun c => tangent_coordinates_of_smoothness ℂ K fg (Fin n) s D coordForm (Fin (M + 1)) _ (embed2 hxProp t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := exists_birational_specialization_of_prime ir.prime h t hxProp t' fun c => (hx c).1
  obtain ⟨degreeBound, hb⟩ := eventually_exists_bounded_ideal_generators fun c => BoundContext.defectIdeal ℂ fun i => x i / x c
  obtain ⟨degBoundA, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨degBoundFG, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, hFDeg, hF⟩ := hb (M + degreeBound + degBoundA + degBoundFG) (by omega)
  refine ⟨M + degreeBound + degBoundA + degBoundFG, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), hFDeg, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, hJProp⟩ := tg c q fun G hG => (span_vanishing_and_tangent k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => hJProp w fun G hG => (span_vanishing_and_tangent k G ((hF c).ge hG)).2 w hw⟩
end UniformPoints2.ComplexSpecialization
