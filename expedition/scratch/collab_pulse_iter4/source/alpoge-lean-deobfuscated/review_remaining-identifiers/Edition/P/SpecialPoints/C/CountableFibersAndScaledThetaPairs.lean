/- Reading edition
Uses bounded field extensions for countable fibers to derive theta lift estimates from
scaled pairs and a related bound for scaled self-pairs.
-/

import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.N.NormalizedThetaChartsAndCongruences
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.M.ModularAlgebraicityOfSlashes

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues
open PureShimura2 Matrix PureShimuraBounds2.K PureShimuraBounds2.Setup6 IntermediateField
open Z.ThetaRatiosAndUnitValues (point2 dominanceTransferBound weight_polynomial_matrix_bound prob dist2)
open Module (finrank)
theorem countable_fiber_field_extension_bound : countableFiberFieldExtensionBound := fun κ κ' _ _ R G p q k η B n n' g h c s => A_comp_eq_add (j := 1) (k := 2) ▸ everyAtom.affineHeight2 κ κ' _ p q k η (hundred_le_lam B) (standardProductBasis n) (standardProductBasis n') s
  ((everyAtom.complex_fiber_witnesses (κ → ℂ) (κ' → ℂ) R B (by simpa [lexKey, FiniteCoords.ι] using n) (by simpa [lexKey, FiniteCoords.ι] using n') _ g () p q h).2 c).1
theorem cast_finrank_pos {R r r' : ℕ} (B : ScaleAtLeast65536 R) (h : r ≤ R) (h' : r' ≤ R) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : coeffBound2 R G) (j) :
    coeffBound2 (A 1 R) fun u => G u ∧ u.2 j = 1 := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨h⟩
  have : levelPowerOperator (hFrame7 B) r' 0 := ⟨h'⟩
  have := IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g
  exact predicate_bound_ack_six B
theorem theta_lift_bound_of_scaled_pairs : thetaLiftFromScaledPairs := by
  rintro D D' C C' α z R B r r' ⟨P, P0, d, -, e⟩ mem g y k η ⟨hy, hyProp, -, -⟩ ⟨h0, s, s0, hs⟩
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (IntGL D.n) := Units.val_injective.countable
  have hFinrankLe : finrank ℚ ℚ⟮C'.ζ 3⟯ ≤ R := (adjoin.finrank hζ.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ _
    ((Polynomial.aeval_map_algebraMap ℚ _ P).trans e)) ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0)).trans (Polynomial.natDegree_map_le.trans d))
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C'.base 3 three_pos dvd_rfl).1.model.ne _ (mem y hy))
  obtain ⟨k', hScaledNLe, hFirstCardLe, hAMulNLe, h1, t, t0, htSpec⟩ := countable_fiber_field_extension_bound _ _ _ _ (s • C.θ 3 y) _ (ℚ⟮C'.ζ 3⟯ ⊔ k) η (hundred_le_lam B) (standardProductBasis (by simpa)) (standardProductBasis (by simpa)) (cast_finrank_pos B r r' g j)
    ⟨⟨y, hy, s, _, s0, inv_ne_zero n, rfl⟩, inv_mul_cancel₀ n⟩ ((Set.countable_range fun γ i => C'.θ 3 (realMatrix α *ᵥ act2 γ y + z) i /
      C'.θ 3 (realMatrix α *ᵥ act2 γ y + z) j).mono fun q ⟨⟨x, hx, a, b, a0, hbProp, u⟩, v⟩ => by
        obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ hy _ hx).1 (point2 ⟨s, s0, rfl⟩ ⟨a, a0, congrArg Prod.fst u⟩)
        exact ⟨γ, (weight_polynomial_matrix_bound ⟨b, hbProp, congrArg Prod.snd u⟩ v).2⟩) ⟨inferInstance, h0, 1, one_ne_zero, Option.forall.2 ⟨⟨by simp, by simpa using isIntegral_one,
      by simpa⟩, fun i => (one_mul (s * C.θ 3 y i)).symm ▸ ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩⟩
  rw [A_comp_eq_add] at hFirstCardLe htSpec
  replace htSpec := fun i => (mul_assoc t (C'.θ 3 (realMatrix α *ᵥ y + z) j)⁻¹ (C'.θ 3 (realMatrix α *ᵥ y + z) i)).symm ▸ htSpec (some i)
  have s1 := mul_ne_zero t0 (inv_ne_zero n)
  have h2 := add_nonneg h0 zero_le_one
  refine ⟨k', le_sup_right.trans hScaledNLe, hFirstCardLe.trans ((Nat.mul_le_mul_left _ (finrank_sup_le _ _)).trans ((mul_assoc _ _ _).ge.trans
    (Nat.mul_le_mul_right _ (up (segmentProfile B le_rfl (standardProductBasis hFinrankLe)))))), ⟨mem y hy, hAMulNLe, hScaledNLe (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i l => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h2, _, s1, fun i => ⟨(htSpec i).1, (htSpec i).2.1, fun σ => ((htSpec i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ack_iterate_mono_index (by omega))) h2))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (htSpec i).1 (htSpec l).1
theorem theta_self_bound_of_lattice_index (defectIdeal : LatticeIndexBound) : thetaBoundFromScaledSelfPairs := fun D C R B r g c => by
  have im := (C.base 3 three_pos dvd_rfl).1.model.image
  have := ((defectIdeal Unit _ (A 1 R) (fun u => ∃ v, scaledThetaPairs D.X (C.θ 3) (C.θ 3) (v, u.2) ∧ u.2 c = 1) () (hundred_le_lam B) (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam B) (k := 0)) (standardProductBasis (by simpa)) (by
    generalize scaledThetaPairs D.X (C.θ 3) (C.θ 3) = G at g
    have : levelPowerOperator (hFrame7 B) (C.r 3) 0 := ⟨r⟩
    have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) g).comp
    exact predicate_bound_ack_six B)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  refine ⟨{f ∈ MvPolynomial.vanishingIdeal ℂ {u | ∃ v, scaledThetaPairs D.X (C.θ 3) (C.θ 3) (v, u) ∧ u c = 1} | productCoeff (A 9 (A 1 R)) f}, fun P h => AlgebraicHeight.permutation_expansion_mono h.2 (A_comp_eq_add.trans_le (ack_iterate_mono_index (by omega))), fun u ⟨T, t, o⟩ => ⟨fun h => ?_, fun ⟨x, m, n, e⟩ P h => ?_⟩⟩
  · replace h := this.le.trans ((Ideal.span_le (I := RingHom.ker (MvPolynomial.eval u))).2 h)
    have e : u c = 1 := by simpa [sub_eq_zero] using h (show .X c - 1 ∈ _ from fun v ⟨_, _, e⟩ => by simpa [sub_eq_zero] using e)
    obtain ⟨x, m, q⟩ := im u (fun z => by simp [z] at e) ⟨T, t, o⟩ fun d P a b => h (show P ∈ _ from
      MvPolynomial.mem_vanishingIdeal_iff.2 fun v ⟨_, ⟨x, m, _, s, _, _, q⟩, _⟩ => by
        obtain rfl : v = s • C.θ 3 x := congrArg Prod.snd q
        rw [MvPolynomial.aeval_eq_eval, scaleFactor5.K.eval_smul_of_isHomogeneous8 a, b x m, mul_zero])
    exact ⟨x, m, weight_polynomial_matrix_bound q e⟩
  · obtain ⟨s, s0, q⟩ := dominanceTransferBound n
    exact h.1 u ⟨_, ⟨x, m, s, s, s0, s0, Prod.ext rfl (e.symm.trans q)⟩, e ▸ div_self n⟩
end PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues
