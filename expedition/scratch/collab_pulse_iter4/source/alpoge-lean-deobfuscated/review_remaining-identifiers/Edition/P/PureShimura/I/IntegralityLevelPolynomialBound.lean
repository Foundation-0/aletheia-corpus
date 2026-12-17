/- Reading edition
Proves that the integrality level statement holds with exponent five, producing a bounded
denominator scale for compatible congruence subgroups from rational lattice data.
-/

import P.PureShimura.K.KillingFormIntegralityCongruence
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.L.LevelCongruenceCompatibilityBound
import P.PureShimura.C.CentralizerLiftHeightBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.IntegralityLevel2
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator)
variable {D D' : Datum2} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : SquareMatrix D.n ℝ}
theorem integrality_level_bound_holds : LevelCongruenceExplicitStatement := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, cartanForm_map_one, hq⟩ := den_dvd_iff_mul_mem_range.1 b.1
  choose P hParam3 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : Datum2, (killingMatrix2 D.L ℤ).det ≠ 0 := fun D z => killing_det_ne_zero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, hdEq⟩ : ∃ d, d = (killingMatrix2 D.L ℤ).det * (killingMatrix2 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have hPolyEq := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hdEq
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (hdEq ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [hdEq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have hMapMul : ∀ {n} (A B : SquareMatrix n ℤ), LinearGroup.queryKey (A * B) = LinearGroup.queryKey A * LinearGroup.queryKey B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have cartanForm_map_one : ∀ {n}, LinearGroup.queryKey (1 : SquareMatrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : SquareMatrix n ℤ), LinearGroup.queryKey (1 + t • A) = 1 + t • LinearGroup.queryKey A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.level2 (M * (3 * d.natAbs)), ∃ G, sameValueAt (3 * M) G 1 ∧ LinearGroup.queryKey G * p = p * queryKey γ' ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ω * LinearGroup.queryKey G = LinearGroup.queryKey G * ω := fun γ' h => by
    choose Z z using (((canonical_heights_holds3 D' _).1 γ').1 h).2
    have e : queryKey γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • LinearGroup.queryKey (of Z) :=
      (congrArg LinearGroup.queryKey (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, LinearGroup.congr_refl2, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := centralizer_lift_height_bound s' (s := LinearGroup.queryKey (of Z)) fun ω w => (LinearGroup.evaluation_eq_and_mem_of_height_bounds (Nat.pos_of_ne_zero M0)).1 (by
      have := commute_of_mem_congruenceSubgroup ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [realMatrix] using congrArg (Rat.cast : ℚ → ℝ) (hParam3 i j)) t1 t2
    have g : LinearGroup.queryKey (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← hdEq, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, hGSpec⟩ := A γ' h
  obtain ⟨G', -, f2, hf2Spec⟩ := A _ (inv_mem h)
  have hGammaPrime := (((canonical_heights_holds3 D' _).1 γ').1 h).1
  have hMatrixCastInjective := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := hMatrixCastInjective ((hMapMul ..).trans ((unique_of_compatible b (fun ω w => by rw [← mul_assoc, hGSpec ω w, mul_assoc, hf2Spec ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show queryKey γ' * queryKey γ'⁻¹ = 1 from (cast_integral_matrix_inv_products γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans cartanForm_map_one.symm))
  let γ : IntGL D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.harm D.L (LinearGroup.queryKey G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (LinearGroup.queryKey G) ∘ₗ adLinear D.L ℚ)
      (LinearMap.mulRight ℚ (LinearGroup.queryKey G) ∘ₗ adLinear D.L ℚ ∘ₗ (LinearGroup.queryKey G).mulVecLin)) fun ω w x => by
    change LinearGroup.queryKey G * ad D.L ℚ _ = ad D.L ℚ (LinearGroup.queryKey G *ᵥ _) * LinearGroup.queryKey G
    rw [mulVec_mulVec _ _ ω, ← hGSpec ω w, ← mulVec_mulVec, (slotOf w).ad, (slotOf w).ad, ← mul_assoc, ← hGSpec ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (unique_of_compatible b (fun ω w => by rw [← mul_assoc, hGSpec ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, hGSpec ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show queryKey γ' * _ = _ from cast_matrix_intertwines_ad hGammaPrime x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.harm D.L G := fun x => hMatrixCastInjective ((hMapMul ..).trans (Eq.trans (by
    rw [show LinearGroup.queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) from LinearGroup.adjoint_map_ringHom D.L (Int.castRingHom ℚ) x, hm, ← LinearGroup.int_cast_mulVec_rat]
    exact congrArg (· * _) (LinearGroup.adjoint_map_ringHom D.L (Int.castRingHom ℚ) _).symm) (hMapMul ..).symm))
  have hyBaseMem : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : IntGL D.n) (g' : IntGL D'.n), L.harm D.L g.1 → queryKey g * p = p * queryKey g' → g' ∈ D'.level2 (M * (3 * d.natAbs)) → act2 g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : IntGL n), realMatrix (queryKey g) = hgZero2 ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : act2 g (reindexRat p D'.y₀) = reindexRat p (act2 g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show hgZero2 ℝ g * realMatrix p = realMatrix p * hgZero2 ℝ g' by
      simpa only [ratMatrixToReal_mul, r] using congrArg realMatrix e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (hgZero2 ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ hyBaseMem, u⟩ (Set.forall_mem_image.2 fun _ c => L.harm.periodPoints2 (fun x => ?_) (cast_integral_matrix_inv_products g).1 (mem_periods_of_mem_domain c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((canonical_heights_holds3 D' _).1 g').1 m).1.2.le ⟨_, hyBaseMem, rfl⟩))).symm
    rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg LinearGroup.IntegralAdjointCasts.frameZeroSet (a (Pi.single i 1))
    rw [map_mul, map_mul, LinearGroup.IntegralAdjointCasts.cast_ad_int, LinearGroup.IntegralAdjointCasts.cast_ad_int, LinearGroup.IntegralAdjointCasts.intMatrixToRat_mul, show countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [countable_algebraicClosure_rat, matrixCentralizer, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← arithmeticAction_one_apply D.X, ← mul_inv_cancel γ, arithmeticAction_mul_apply]
    exact Set.image_mono (mv γ⁻¹ _ (hz.inv2 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩
end PureShimura2.ModularFunctionBounds.IntegralityLevel2
