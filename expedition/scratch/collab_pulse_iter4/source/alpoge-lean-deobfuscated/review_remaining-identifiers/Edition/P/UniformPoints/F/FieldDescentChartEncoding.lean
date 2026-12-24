/- Reading edition
Combines descent of bounded objects, irreducible ideal facts and analytic frame
coordinates to show that encoded witnesses yield charts.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates
import P.UniformPoints.I.ImplicitDerivativeAlgebraicity

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescent
open MvPolynomial IntermediateField Set
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open SmoothHypersurfaces2.Vojta (HasBoundedRationalExpression HasBoundedImplicitDerivative)

theorem encoded_witness_gives_chart (exists_finite_generators3 : UniformPoints2.boundedObjectsDescend) (irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.encodedWitnessGivesChart := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, hChiCont, hOffset, hRelDeg, hTorsion, z, q0, hBounded, hAux, hPotential, hRoots, e⟩ := pb
  obtain ⟨c1, c2⟩ := exists_finite_generators3 k K φ ι y
  choose a₀ hLiftEq31 using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (hLiftEq31 l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have hComp : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have hMemAdjoin : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [hComp] at hq
  choose liftedCoords5 eη using fun o => SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.bounded_rational_value_in_range φ (hq o).2
  obtain rfl : η' = φ ∘ liftedCoords5 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ hChiCont
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A hOffset
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B hRelDeg
  rw [hComp] at hη
  have top' : adjoin k (range liftedCoords5) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => mem_of_bounded_rational_expression ((SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.has_bounded_rational_expression_map_iff φ).1 (hη o)) _ (hMemAdjoin liftedCoords5)))
  have hExists : ∀ j, ∃ w, HasBoundedImplicitDerivative n (Sum.elim (algebraMap k K ∘ a₀) (liftedCoords5 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := hRoots j
    replace h : HasBoundedImplicitDerivative n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (liftedCoords5 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := hComp (liftedCoords5 ∘ some) ▸ h
    choose w hw using SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.exists_preimage_of_hasBoundedImplicitDerivative φ h
    rw [← funext hw] at h
    exact ⟨w, (SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer.has_bounded_implicit_derivative_map_iff φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w hImplicit hw using hExists
  have hTrBasis : IsTranscendenceBasis k (liftedCoords5 ∘ some) := is_transcendence_basis_of_basis_algebraic tb fun j => isAlgebraic_of_implicit_expression (hImplicit j) _ (hMemAdjoin _)
  obtain ⟨D, hD, -⟩ := (hDualDerivations k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ hTrBasis).1
  have hDet : (Matrix.of v).det = φ (map_log_jacobian_det D (η ∘ .inr)) := by
    rw [map_log_jacobian_det, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (partial_derivative_eq_of_implicit (hImplicit j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (hD.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, eval_map_eq_map_eval] at hBounded
  rw [eval_map_eq_map_eval] at q0 hAux
  rw [eval_map_comp_algebra_map_eq_map_aeval] at z
  rw [eval_map_comp_algebra_map_eq_map_aeval, eval_map_comp_algebra_map_eq_map_aeval, hDet, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨liftedCoords5, q₀, χ, A, B, i, D, top', hD, ((irreducible_ideal_facts_proof k ℂ _).1 cl χ).1 hTorsion, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 hBounded, (map_ne_zero _).1 hAux,
    (map_eq_zero (φ.comp (algebraMap k K))).1 hPotential, φ.injective e⟩
end UniformPoints2.FieldDescent
