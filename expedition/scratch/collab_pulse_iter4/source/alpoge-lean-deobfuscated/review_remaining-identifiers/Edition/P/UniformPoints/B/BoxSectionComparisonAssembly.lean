/- Reading edition
Combines an initial comparison hypothesis with analytic frame coordinates, valuation
coordinate properties and an additional estimate to derive the target comparison
statement.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.U.UniformDenominatorClearing
import P.AdditionalResults.B.BoundedDegreeFieldGenerators
import P.UniformPoints.G.GeneratingBasesAndDegreeEstimates
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoxSectionComparison.S
open GT
open MvPolynomial (aeval)
theorem box_section_comparison_of_inputs (degree_bound_of_iso_input : UniformPoints2.S.minimalRelationDegreeBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) : UniformPoints2.S.boundedRationalTranscendenceBasis := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp gpAux W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, tbSpec, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds2.FinitelyGeneratedExtension k W) ∧ ∃ d ≠ (0 : L), ∀ g, Regular2 D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, coordForm, sixteenSymplecticForm, genericFiberComparison, h⟩ := UniformBounds2.BoundedFieldRepresentations.pull hDualDerivations (fun O o => UniformBounds2.TowerTransitivityReduction.integral_or_comap_isDVR O o _) ξ gpAux tb tbSpec
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := UniformBounds2.AdaptedBasisValuations.exists_uniform_denominator2 hDualDerivations hAdaptedBasisProps coordForm eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ sixteenSymplecticForm gpAux fun θ hθ => by
      obtain ⟨a, a1, e, heSpec⟩ := exists_bounded_polynomials_for_basis_extension coordForm.tb sixteenSymplecticForm hθ δ
      have := degree_bound_of_iso_input k L N δ X ξ cut gp gpAux (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) coordForm.tb.1 heSpec
      exact ⟨R, fun z => heSpec (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ genericFiberComparison), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := UniformBounds2.BoundedFieldRepresentations.point_bound_of_tuples_and_lattice ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (le_add_two_pow_two_pow rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, hRegular, a, w, hWidthBound, hDistBound, ternaryWeights⟩ := embed2 fg tb (va n k W z D fg UniformBounds2.BoundedFieldRepresentations.interp tb tbSpec gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, hWidthBound, hDistBound, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, hbSpec, hbBound⟩ := h g a
  choose P p1 p2 using fun o => exists_bounded_aeval_of_mem_span (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (ternaryWeights o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 hRegular)
  refine ⟨P, b, p1, hbSpec, hbBound.trans_ne n0, fun o => ?_⟩
  rw [hbBound, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end UniformPoints2.BoxSectionComparison.S
