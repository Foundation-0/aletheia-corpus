/- Reading edition
Shows that if every geometric fiber point is formally smooth or an étale node, then each
affine chart has smooth-or-node local models at primes, giving geometric reducedness for
proper morphisms.
-/

import P.SurfaceInequalities.E.EtaleLocalNodeAndReducedness

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.fibre_identities_of_node_criteria
open CategoryTheory AlgebraicGeometry SmoothCurveData Limits
open scoped TensorProduct

theorem has_smooth_or_nodal_fibre_chart {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode2 (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : HasSmoothOrNodalFibreChart k q := by
  obtain ⟨j, _, hj, -⟩ := exists_open_immersion_spec_base_change (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact has_fibre_chart_of_smooth_or_node _ j hj ⟨q, hq⟩ (h k _ _)

theorem geometrically_reduced_of_smooth_or_nodal {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode2 (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine geometrically_reduced_of_affine_cover f fun B _ _ a _ ha K _ _ => ?_
  have := is_reduced_of_local_models (has_smooth_or_nodal_fibre_chart f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.fibre_identities_of_node_criteria
