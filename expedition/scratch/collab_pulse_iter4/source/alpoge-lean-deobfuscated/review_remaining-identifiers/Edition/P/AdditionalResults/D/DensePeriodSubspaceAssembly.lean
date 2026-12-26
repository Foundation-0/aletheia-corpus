/- Reading edition
Combines analytic frame coordinates, a subgroup comparison property and a bounded field
extension hypothesis to conclude that a certain period subspace is the whole space, with
predicates defined elsewhere.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField DerivationHeights.Frame2.J

theorem sub2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (s0 : UniformBounds2.jacobianBoundUnderEmbedding) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformBounds2.GeneralTypeStableUnderBaseChange := by
  classical
  intro k F L _ _ _ _ _ _ _ _ K _ _ j hG fg halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨factorialBoundedForms, n, z, D, m, g, tb, du, m0, hRegularOfDiff, hRelZero, r1⟩ := hG
  have hz : TranscendenceBasisWithDualDerivations z D := ⟨factorialBoundedForms, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have al := isAlgebraic_adjoin_comp j z tb.isAlgebraic_field halg
  obtain ⟨τ, _, y, hy⟩ := exists_finite_transcendenceBasis_of_fg _ al
  obtain ⟨D', hD, -⟩ := (hDualDerivations F L fg τ y hy).1
  obtain ⟨φ, hPhiSpec, hφ⟩ := s0 k F L K j (Fin n) τ z D y D' hz hD halg
  refine (hundred_le_lam F L fg τ y D' hD (Fin n) (j ∘ z)).2 al m m0 (φ ^ m * j g)
    (mul_ne_zero (pow_ne_zero _ hPhiSpec) ((map_ne_zero j).2 hRegularOfDiff)) fun O hO => ?_
  have key : ∀ g', GT.Regular2 D m g' → ∃ v : τ → L, (∀ i, v i ∈ O) ∧
      O.valuation (φ ^ m * j g') ≤ O.valuation (map_log_jacobian_det D' v) ^ m := by
    intro g' r
    have ex : ∃ (a : K) (u : Fin n → K), j a ∈ O ∧ (∀ i, j (u i) ∈ O) ∧ g' = a * map_log_jacobian_det D u ^ m := by
      rcases integral_or_comap_isDVR O hO.1 (j : K →+* L) with h | h
      · refine ⟨g', z, h _, fun i => h _, ?_⟩
        unfold map_log_jacobian_det
        rw [du, Matrix.det_one, one_pow, mul_one]
      · obtain ⟨a, u, e⟩ := r _ h fun c => by
          show j (algebraMap k K c) ∈ O
          rw [j.commutes, IsScalarTower.algebraMap_apply k F L]
          exact hO.2 _
        exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    obtain ⟨a, u, ha, hu, rfl⟩ := ex
    obtain ⟨v, hWitness, h⟩ := hφ O hO u hu
    rw [one_mul, pow_one] at h
    refine ⟨v, hWitness, ?_⟩
    rw [map_mul j, map_pow j, mul_left_comm, ← mul_pow, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (pow_le_pow_left' h m)
  show HasLogJacobianValuationBound D' O m _ (max 1 (BoundContext.maxValuation2 O (j ∘ z)))⁻¹
  rcases le_or_gt (BoundContext.maxValuation2 O (j ∘ z)) 1 with c | c
  · obtain ⟨v, hWitness, h⟩ := key g hRelZero
    exact ⟨v, hWitness, by rwa [max_eq_left c, inv_one, one_mul]⟩
  · obtain ⟨i₀, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩ fun i => O.valuation ((j ∘ z) i)
    have e' : BoundContext.maxValuation2 O (j ∘ z) = O.valuation (j (z i)) := e
    obtain ⟨v, hWitness, h⟩ := key _ (r1 i)
    refine ⟨v, hWitness, ?_⟩
    rw [max_eq_right c.le, le_inv_mul_iff₀ (one_pos.trans c), e', mul_comm, ← map_mul, mul_assoc, ← map_mul]
    exact h

end UniformBounds2.TowerTransitivityReduction
