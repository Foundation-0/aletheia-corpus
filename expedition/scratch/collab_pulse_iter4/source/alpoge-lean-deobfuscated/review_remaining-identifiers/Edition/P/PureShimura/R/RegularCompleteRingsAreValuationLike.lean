/- Reading edition
Proves that a p-regular p-adically complete ring with maximal ideal (p) is a domain where
every nonzero element is a p-power times a unit and divisibility is total, then builds a
valuation field model.
-/

import P.PureShimura.Q.QuasiperiodicLiftTransportLemmas
import P.PureShimura.C.CongruenceLevelDichotomy

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]

theorem exists_pow_mul_unit (pa : TorsionApproximation p O) (m : (pIdeal p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ (i : ℕ) (u : O), IsUnit u ∧ a = p ^ i * u := by
  have f : FiniteMultiplicity (p : O) a := by_contra fun h => n (eq_zero_of_dvd_all_pow pa (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨c, h, k⟩ := f.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c, isUnit_of_not_p_dvd pa m k, h⟩
theorem isDomain_of_regular_complete (pa : TorsionApproximation p O) (m : (pIdeal p O).IsMaximal) : IsDomain O := by
  have : Nontrivial O := nontrivial_of_ne 1 0 fun h => m.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, u, v, rfl⟩ := exists_pow_mul_unit pa m n
    exact ((pa.1.pow i).mul v.isRegular).1 (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain O
theorem dvd_total2 (pa : TorsionApproximation p O) (m : (pIdeal p O).IsMaximal) (a b : O) : a ∣ b ∨ b ∣ a := by
  by_cases h : a = 0
  · exact .inr (h ▸ dvd_zero b)
  by_cases k : b = 0
  · exact .inl (k ▸ dvd_zero a)
  obtain ⟨i, u, v, rfl⟩ := exists_pow_mul_unit pa m h
  obtain ⟨j, u', v', rfl⟩ := exists_pow_mul_unit pa m k
  exact (le_total i j).imp (fun l => v.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _))
    fun l => v'.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _)
theorem exists_valuation_field_model {ρ : O →+* LaurentSeries K} (pa : TorsionApproximation p O) (m : (pIdeal p O).IsMaximal) (ke : RingHom.ker ρ = pIdeal p O) :
    ∃ (F : Type) (_ : Field F) (ι : O →+* F) (𝒪 : ValuationSubring F), Function.Injective ι ∧
      ∀ x, x ∈ 𝒪 ↔ ∃ o, ρ o ∈ (hOrderAux K).range ∧ ι o = x := by
  have := isDomain_of_regular_complete pa m
  have : ValuationRing O := { cond' := fun a b => (dvd_total2 pa m a b).elim (fun ⟨c, h⟩ => ⟨c, .inl h.symm⟩) fun ⟨c, h⟩ => ⟨c, .inr h.symm⟩ }
  let S := ((hOrderAux K).range.comap ρ).map (algebraMap O (FractionRing O))
  have k : ∀ o, algebraMap O _ o ∈ S ∨ (algebraMap O _ o)⁻¹ ∈ S := fun o => by
    by_cases z : ρ o = 0
    · exact .inl ⟨o, ⟨0, (map_zero _).trans z.symm⟩, rfl⟩
    obtain ⟨u, rfl⟩ := isUnit_of_not_p_dvd pa m fun h => z (ke.ge (mem_span_singleton.2 h))
    exact (ValuationRing.isInteger_or_isInteger (PowerSeries K) (ρ u)).imp (fun h => ⟨_, h, rfl⟩)
      fun ⟨s, h⟩ => ⟨u⁻¹.1, ⟨s, h.trans (map_units_inv ρ u).symm⟩, map_units_inv _ u⟩
  refine ⟨FractionRing O, inferInstance, algebraMap _ _, ⟨S, fun x => ?_⟩, IsFractionRing.injective _ _, fun _ => Iff.rfl⟩
  obtain ⟨o, rfl⟩ | ⟨o, h⟩ := ValuationRing.isInteger_or_isInteger O x
  · exact k o
  · have := k o
    rw [h, inv_inv] at this
    exact this.symm
theorem order_le_order_mul {s : PowerSeries K} {a : LaurentSeries K} (h : hOrderAux K s * a ≠ 0) : a.order ≤ (hOrderAux K s * a).order := by
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), le_add_iff_nonneg_left]
  exact not_lt.1 fun l => left_ne_zero_of_mul h (HahnSeries.coeff_order_eq_zero.1 ((PowerSeries.coeff_coe s _).trans (if_pos l)))

theorem chartExtension_of_components (w : boundedFiberWitnesses) (el : liftingProperty) (selectByKeyOrder : congruenceBaseChangeInvariance) (hc : CongruencePairAlgebraicity) (coordForm : QuasiperiodicLiftProperties) (intervalProjection2 : OverMapsModPEtale) : ChartExtensionStatement := forAllLargePrime_bind selectByKeyOrder <| forAllLargePrime_bind hc <| forAllLargePrime_bind coordForm <| forAllLargePrime_bind intervalProjection2 <|
    of_forall_large_prime fun D 𝒞 p _ e _ h3 _ intervalProjection2 _ coordForm _ hc _ selectByKeyOrder N k M hProdEq a m U φ I _ _ n a' κ V π x' g ⟨m', hmAux, hm, hAlgCoord, F⟩ O K _ _ _ ρ z pa hScalarSub ke hGram => by
  have hIdealMaximal : (pIdeal p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ hScalarSub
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
  let q := RingHom.quotientKerEquivOfSurjective hScalarSub
  obtain ⟨ζ₁, ⟨hZeta, hZetaAux⟩, -⟩ := el p _ _ O η fact_prime ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ (intervalProjection2 M hProdEq c hCSpec M hProdEq a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, absoluteHeight_self⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have hMapOne : normProduct.queryKey (1 : IntGL D.n).1 = 1 := castIntMatrix_one
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b hBSpec c hCSpec 1 (one_mem _) η g₁ η' g₂ o₁ (hMapOne ▸ o₂) O z ζ₁ pa.2 hZetaAux
  rw [hMapOne, adelic_map_one, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨hBSpec, hmAux, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (bounded_mul4 (map_ringHom2 (bounded_mul4 (diagEntryForm (over_gauge_automorphism_lowerTriangular o₂).1) (nonsing_inv (diagEntryForm (over_gauge_automorphism_lowerTriangular o₁).1))) _) (map_ringHom2 (diagEntryForm hAlgCoord) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun hZeta (η' r)).symm)

end PureShimura2.FrobeniusChartsAndTransfer
