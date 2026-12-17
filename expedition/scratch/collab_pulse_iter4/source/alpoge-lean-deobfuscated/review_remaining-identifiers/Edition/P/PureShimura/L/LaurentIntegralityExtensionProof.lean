/- Reading edition
Combines lifting, base change invariance, witness criteria, quasiperiodic lift properties,
and étaleness of transfers to prove that Laurent integrality of tagged slots extends along
chart refinements.
-/

import P.PureShimura.R.RegularCompleteRingsAreValuationLike
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.Q.QuasiperiodicLiftConsequences
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]
theorem laurent_integrality_extends (w : boundedFiberWitnesses) (el : liftingProperty) (selectByKeyOrder : BaseChangeInvariance) (hc : WitnessAndValuationCriteria) (coordForm : QuasiperiodicLiftProperties2) (intervalProjection2 : OverMapsEtale) : LaurentIntegralityExtends := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp selectByKeyOrder <| forAllLargePrimesEnv_mp hc <| forAllLargePrimesEnv_mp coordForm <| forAllLargePrimesEnv_mp intervalProjection2 <|
    forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ intervalProjection2 _ coordForm _ hc _ selectByKeyOrder N k M hProdEq a m U φ I _ _ n a' κ V π x' g ⟨m', hMAux, hm, hAlgebraicCoord, F⟩ O K _ _ _ ρ z pa hRhoSurjective ke hGram => by
  have hIdealMaximal : (pIdeal p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ hRhoSurjective
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, hRingSpec, hRingAux⟩ := exists_valuation_field_model pa hIdealMaximal ke
  have hLocalization := exists_rat_point_near w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (hRingSpec.comp (injective_of_saturated_of_regular (saturated_of_maximal_pIdeal hLocalization.2.2.1 hIdealMaximal.ne_top _) hLocalization.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero fact_prime).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := coordForm M hProdEq a m a' m' N κ V _ x' _ F
  have selectByKeyOrder := selectByKeyOrder _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((selectByKeyOrder.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.approxData.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ hXi Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, coord_cover_eval_one o u])
  obtain ⟨T, hT, t⟩ := ((hc M hProdEq a m a' m' N κ).2 Q _ _ _ _ ((selectByKeyOrder.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (hRingAux _).2 ⟨_, hGram r, rfl⟩
  obtain ⟨b, hBSpec, c, hCSpec, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.approxData.arithmetic_action_preserves_curve _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = hOrderAux K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (hRingAux _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (hRingSpec (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (order_le_order_mul (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective hRhoSurjective
  obtain ⟨ζ₁, ⟨hZeta, hZetaAux⟩, -⟩ := el p _ _ O η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hProdEq c hCSpec M hProdEq a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, absoluteHeight_self⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have hMapOne : normProduct.queryKey (1 : IntGL D.n).1 = 1 := castIntMatrix_one
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b hBSpec c hCSpec 1 (one_mem _) η g₁ η' g₂ o₁ (hMapOne ▸ o₂) O z ζ₁ pa.2 hZetaAux
  rw [hMapOne, adelic_map_one, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨hBSpec, hMAux, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (bounded_mul4 (map_ringHom2 (bounded_mul4 (diagEntryForm (over_gauge_automorphism_lowerTriangular o₂).1) (nonsing_inv (diagEntryForm (over_gauge_automorphism_lowerTriangular o₁).1))) _) (map_ringHom2 (diagEntryForm hAlgebraicCoord) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun hZeta (η' r)).symm))
end PureShimura2.FrobeniusChartsAndTransfer
