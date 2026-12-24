/- Reading edition
Combines several analytic frame, integrality and height-transfer hypotheses into a single
assembled statement whose precise content depends on definitions not shown here.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.D.DescendedSectionsAtValuations
import P.AdditionalResults.J.JacobiansOverTranscendenceBases
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DescendedSections
open MvPolynomial IntermediateField Set
open DerivationHeights.Frame2.J (map_log_jacobian_det)

theorem sum_product_of_injective_placement (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (dichotomy4 : UniformBounds2.jacobianBoundOrAdaptedBasis) (uniformBound5 : UniformBounds2.LocalSeparationAndMonogenicity) (coordBounds2 : UniformBounds2.localJacobianBoundProperties) (irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts) : UniformPoints2.AbsoluteValueDegreeRepresentation := by
  intro k K _ _ _ _ fg σ _ _ u D coordForm ac m m0 f hNotBound
  obtain ⟨O, hRight, hNotHeight⟩ : ∃ O, UniformBounds2.IsDiscreteValuationRingOver k O ∧ ¬ UniformBounds2.HasLogJacobianValuationBound D O m f 1 := by
    by_contra n
    exact hNotBound fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := coordBounds2 k K fg σ u D coordForm O hRight
  obtain ⟨w, i, hwSpec, un⟩ := (dichotomy4 k K fg σ u D coordForm O hRight).resolve_left fun h => hNotHeight (by
    clear hNotHeight hNotBound
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 hwSpec un, one_mul] at hNotHeight
  obtain ⟨⟨D', hDualD, -⟩, ch⟩ := hDualDerivations k K fg σ w hwSpec.1
  have hProdOne : map_log_jacobian_det D w * map_log_jacobian_det D' u = 1 := ((ch u D coordForm).2 D' hDualD u).symm.trans (UniformBounds2.AdaptedBasisValuations.jacobian_dual_eq_one coordForm.dual)
  have g1 : f * map_log_jacobian_det D' u ^ m ∉ O := fun o => hNotHeight (by
    have : f = f * map_log_jacobian_det D' u ^ m * map_log_jacobian_det D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (map_log_jacobian_det D' u), hProdOne, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * map_log_jacobian_det D' u ^ m = g at g1
  have hgNe : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, hThetaSpec, e0, c0, d0⟩ := (uniformBound5 k K fg σ O w i hwSpec).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have hAdjoinMem : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ localSubring k O (η ∘ some) := fun a => exists_poly_ratio_unit hwSpec.2.1 hwSpec.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := aeval_mem_of_mem hRight.2 fun o => by
    cases o
    exacts [mem_of_monic_root2 O hThetaSpec e0 c0, UniformBounds2.AdaptedBasisValuations.coord_mem_valuationSubring hwSpec.2.1 hwSpec.2.2 _]
  obtain ⟨s, s1, s2, hsSpec⟩ := exists_unit_mul_mem O θ χ₀ (localSubring k O η) hThetaSpec e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := hAdjoinMem a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, hABSpec, eA⟩ := mem_of_unit_mul_mem5 s1 s2 hsSpec
  obtain ⟨ψ, Q, hPsiSpec, e1, d1⟩ := exists_polynomial_lift η χ₀ fun n => hAdjoinMem _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, hPsiSpec, one_mul]
    exact d0
  obtain ⟨hPresentation, hMinPoly⟩ := (irreducible_ideal_facts_proof k K σ).2 η hwSpec.1.1
  obtain ⟨χ, hChiSpec, ir⟩ := hMinPoly fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((hPresentation χ hChiSpec ir).le (RingHom.mem_ker.2 e2))
  have hChiEval : aeval η χ = 0 := RingHom.mem_ker.1 hChiSpec
  rw [pderiv_mul, map_add, map_mul _ χ, hChiEval, zero_mul, add_zero] at d2
  obtain ⟨q, hqMonic, hqEval⟩ := exists_point_of_residue mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, hABSpec, one_mul])
  rw [map_mul, map_mul] at hqMonic
  refine ⟨η, q, χ, A, B, i, D', ?_, hDualD, ir, hChiEval, hqEval χ (by rw [hChiEval, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul hqMonic), right_ne_zero_of_mul hqMonic,
    (eval_X _).symm.trans (hqEval (X (some i)) (by rw [aeval_X]; exact hwSpec.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, hgNe]
end UniformPoints2.DescendedSections
