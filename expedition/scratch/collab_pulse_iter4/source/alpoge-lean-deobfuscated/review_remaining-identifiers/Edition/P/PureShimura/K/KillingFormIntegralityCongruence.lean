/- Reading edition
Shows integrality of traces and Killing-form products with projectors, relates Killing
matrices across embeddings via adjugates, and derives that congruence subgroups transfer
between levels with polynomial bounds.
-/

import P.PureShimura.L.LevelCongruenceCompatibility
import P.PureShimura.R.ReductionSectionIntertwining
import P.PureShimura.I.IntegralAdjointCastsAndCommutation
import P.PureShimura.F.FixedFormForcesIdentityEndomorphism
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.IntegralityLevel2
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator)

theorem isIntegral_trace4 {n : ℕ} {A : SquareMatrix n ℝ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  have k := map_isIntegral_int (algebraMap ℝ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), show algebraMap ℝ ℂ A.trace = ((algebraMap ℝ ℂ).mapMatrix A).trace from by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun μ m => ?_
  obtain ⟨P, a, b⟩ := k
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval ((algebraMap ℝ ℂ).mapMatrix A) P = 0 from b] at this
  exact ⟨P, a, by_contra fun z => spectrum.mem_iff.1 this (by
    rw [sub_zero]; exact (Ne.isUnit ((Polynomial.eval_map _ μ).trans_ne z)).map _)⟩
theorem isIntegral_idempotent_mul {R : Type} [Ring R] {e A : R} (i : e * e = e) (c : Commute e A) (h : IsIntegral ℤ A) : IsIntegral ℤ (e * A) := by
  obtain ⟨P, a, b⟩ := h
  have k : ∀ P : Polynomial ℤ, e * Polynomial.aeval (e * A) P = e * Polynomial.aeval A P := fun P => by
    simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, c.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine ⟨Polynomial.X * P, Polynomial.monic_X.mul a, (map_mul (Polynomial.aeval (e * A)) _ _).trans ?_⟩
  rw [Polynomial.aeval_X, congrArg (· * _) c.eq, mul_assoc, k, show Polynomial.aeval A P = 0 from b, mul_zero, mul_zero]
def MultiIndex2 {l m : Type} (A : Matrix l m ℝ) : Prop := ∀ i j, A i j ∈ integralClosure ℤ ℝ
theorem MultiIndex2.mul {l m o : Type} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m o ℝ} (h : MultiIndex2 A) (k : MultiIndex2 B) : MultiIndex2 (A * B) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem intCast_entries_integral {l m : Type} (A : Matrix l m ℤ) : MultiIndex2 (A.map (Int.cast : ℤ → ℝ)) := fun _ _ => intCast_mem _ _
variable {D D' : Datum2} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : SquareMatrix D.n ℝ}
theorem killing_mul_projector_integral (a : adjointProjector D e) : MultiIndex2 (killingMatrix2 D.L ℝ * e) := fun i j => by
  have z : ∀ i, ad D.L ℝ (Pi.single i 1) = (D.L.c i).map (Int.castRingHom ℝ) := fun i => by simp [ad, Pi.single_apply]
  rw [show (killingMatrix2 D.L ℝ * e) i j = Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ e *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply],
    killing_eq_trace_ad_mul, a.1.ad, ← mul_assoc, a.1, mul_assoc]
  refine isIntegral_trace4 (isIntegral_idempotent_mul a.2.1 (Commute.mul_right (a.1 _).symm (a.1 _).symm) ?_)
  rw [z, z, ← Matrix.map_mul]
  exact map_isIntegral_int (Int.castRingHom ℝ).mapMatrix (Matrix.isIntegral _)
theorem adjoin_eq_ev (D : Datum2) : (killingMatrix2 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * killingMatrix2 D.L ℝ = ((killingMatrix2 D.L ℤ).det : ℝ) • 1 := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul (killingMatrix2 D.L ℤ))
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at this
  exact this
theorem killing_intertwine_transpose {π s} (a : adjointProjector D e) (S : Sc D' D π e s) : killingMatrix2 D'.L ℝ * s = πᵀ * killingMatrix2 D.L ℝ := by
  have k : killingMatrix2 D'.L ℝ * (s * π) = πᵀ * killingMatrix2 D.L ℝ * π := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec v (_ * killingMatrix2 D.L ℝ), ← mulVec_mulVec _ πᵀ, dotProduct_mulVec u πᵀ, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, S.ad, S.ad,
      S.pm.1.ad, ← Matrix.mul_assoc _ _ s, trace_mul_comm _ s]
    simp only [← Matrix.mul_assoc]
    rw [← S.pm.1 u, Matrix.mul_assoc _ s π, Matrix.mul_assoc _ s π, mul_assoc _ (s * π) (s * π), S.pm.2.1]
  rw [← S.isFormula_set_eq, ← S.hOrderAux, ← Matrix.mul_assoc s, ← Matrix.mul_assoc, k, Matrix.mul_assoc, S.hOrderAux, Matrix.mul_assoc, ← a.1.killingMatrix2, ← Matrix.mul_assoc,
    ← transpose_mul, S.idem_mul_proj]
theorem den (s : isIrreducibleDatum D) (s' : isIrreducibleDatum D') (b : AdmissibleExtension D' D p N X) {q : ℕ} {P : Matrix _ _ ℤ} (hParam3 : P.map (Int.cast : ℤ → ℝ) = (q : ℝ) • realMatrix p) {T : SquareMatrix D.n ℚ} {Z : SquareMatrix D'.n ℤ}
    (h : T * p = p * LinearGroup.queryKey Z) (c : ∀ ω ∈ boundedIntegralGeneratorData D, ω * T = T * ω) : ∃ B, LinearGroup.queryKey B = ((killingMatrix2 D.L ℤ).det * (killingMatrix2 D'.L ℤ).det * q ^ 2 : ℤ) • T := by
  obtain ⟨r, e, σ, a, e1, -, S, -⟩ := transportModel s' s b
  have h' : realMatrix T * realMatrix p = realMatrix p * Z.map (Int.cast : ℤ → ℝ) := by
    rw [← ratMatrixToReal_mul, h, ratMatrixToReal_mul]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have k : (((killingMatrix2 D.L ℤ).det : ℝ) * (killingMatrix2 D'.L ℤ).det * q ^ 2) • realMatrix T = ∑ i, (killingMatrix2 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (killingMatrix2 D.L ℝ * e i) *
      P.map (Int.cast : ℤ → ℝ) * Z.map (Int.cast : ℤ → ℝ) * (killingMatrix2 D'.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (P.map (Int.cast : ℤ → ℝ))ᵀ * (killingMatrix2 D.L ℝ * e i) := by
    rw [← mul_one (realMatrix T), ← e1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (map _ _) (killingMatrix2 D.L ℝ), adjoin_eq_ev, hParam3, transpose_smul, Matrix.mul_assoc _ _ (killingMatrix2 D.L ℝ * e i), Matrix.smul_mul _ (realMatrix p)ᵀ, ← (a i).1.killingMatrix2,
      ← Matrix.mul_assoc (realMatrix p)ᵀ, ← transpose_mul, ← killing_intertwine_transpose (a i) (S i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, one_mul]
    rw [← Matrix.mul_assoc _ (killingMatrix2 D'.L ℝ), adjoin_eq_ev, ← Matrix.mul_assoc (realMatrix p), ← h', Matrix.mul_assoc, ← Matrix.mul_assoc (e i), slot_commute_rat c (a i).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_assoc (realMatrix T), ← Matrix.mul_assoc (e i), (S i).hOrderAux]
    exact congrArg (· • _) (by ring)
  choose B hB using fun i j => IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℝ)
    (x := (((killingMatrix2 D.L ℤ).det * (killingMatrix2 D'.L ℤ).det * q ^ 2 : ℤ) • T) i j)).1 (by
      have := sum_mem (t := Finset.univ) fun l _ => ((((((intCast_entries_integral (killingMatrix2 D.L ℤ).adjugate).mul (killing_mul_projector_integral (a l))).mul (intCast_entries_integral P)).mul (intCast_entries_integral Z)).mul
        (intCast_entries_integral (killingMatrix2 D'.L ℤ).adjugate)).mul (intCast_entries_integral Pᵀ)).mul (killing_mul_projector_integral (a l)) i j
      rw [← Matrix.sum_apply, transpose_map, ← k] at this
      convert (mem_integralClosure_iff ..).1 this using 1
      simp [realMatrix, -zsmul_eq_mul]; simp))
  exact ⟨of B, Matrix.ext hB⟩
open LinearGroup.IntegralAdjointCasts in
theorem commute_of_mem_congruenceSubgroup {γ : IntGL D.n} (d : 3 ∣ M) (h : γ ∈ D.level2 M) : ∀ ω ∈ boundedIntegralGeneratorData D, ω * queryKey γ = queryKey γ * ω := fun ω w => by
  obtain ⟨a, b⟩ := ((canonical_heights_holds3 D M).1 γ).1 h
  obtain ⟨t, z, -, t0, hzSpec, -⟩ := LinearGroup.exists_common_denominator_matrix ω ω
  have hMapMul4 : ∀ A B : SquareMatrix D.n ℤ, LinearGroup.queryKey (A * B) = LinearGroup.queryKey A * LinearGroup.queryKey B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have k : ∀ z, ConsistentWithZero (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := eq_of_consistent LinearGroup.hCombined3 (hodgeMetric_posDef2 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => LinearGroup.congr_refl2) (fun _ _ => γ.mul_inv ▸ LinearGroup.congr_refl2) (LinearGroup.sameValueAt_of_dvd d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨transpose_hodge_commute (commute_ad_real_of_int c) _, _, fun x => ?_, k z⟩) z (fun x =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ((hMapMul4 ..).trans (Eq.trans ?_ (hMapMul4 ..).symm))) _ (k z)
  · refine (LinearGroup.evaluation_eq_and_mem_of_height_bounds t0).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hzSpec]
    refine (hMapMul4 z γ.1).symm.trans (Eq.trans (congrArg _ ?_) (hMapMul4 γ.1 z))
    conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.harm.inv2 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
  · rw [hzSpec, show LinearGroup.queryKey (ad D.L ℤ x) = _ from LinearGroup.adjoint_map_ringHom D.L (Int.castRingHom ℚ) x, smul_mul_assoc, mul_smul_comm, w]

theorem congruence_level_transfer : LevelCongruenceCompatibility := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, cartanForm_map_one, hq⟩ := den_dvd_iff_mul_mem_range.1 b.1
  choose P hParam3 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : Datum2, (killingMatrix2 D.L ℤ).det ≠ 0 := fun D z => killing_det_ne_zero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, hdEq⟩ : ∃ d, d = (killingMatrix2 D.L ℤ).det * (killingMatrix2 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (hdEq ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [hdEq, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have hMapMul4 : ∀ {n} (A B : SquareMatrix n ℤ), LinearGroup.queryKey (A * B) = LinearGroup.queryKey A * LinearGroup.queryKey B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have cartanForm_map_one : ∀ {n}, LinearGroup.queryKey (1 : SquareMatrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : SquareMatrix n ℤ), LinearGroup.queryKey (1 + t • A) = 1 + t • LinearGroup.queryKey A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.level2 (M * (3 * d.natAbs)), ∃ G, sameValueAt (3 * M) G 1 ∧ LinearGroup.queryKey G * p = p * queryKey γ' ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ω * LinearGroup.queryKey G = LinearGroup.queryKey G * ω := fun γ' h => by
    choose Z z using (((canonical_heights_holds3 D' _).1 γ').1 h).2
    have e : queryKey γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • LinearGroup.queryKey (of Z) :=
      (congrArg LinearGroup.queryKey (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, LinearGroup.congr_refl2, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := LinearGroup.queryKey (of Z)) fun ω w => (LinearGroup.evaluation_eq_and_mem_of_height_bounds (Nat.pos_of_ne_zero M0)).1 (by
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
  obtain ⟨G', -, f2, hCombined3⟩ := A _ (inv_mem h)
  have hGammaPrime := (((canonical_heights_holds3 D' _).1 γ').1 h).1
  have hMatrixCastInjective := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := hMatrixCastInjective ((hMapMul4 ..).trans ((unique_of_compatible b (fun ω w => by rw [← mul_assoc, hGSpec ω w, mul_assoc, hCombined3 ω w, mul_assoc]) (by simp) (by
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
  have hz : L.harm D.L G := fun x => hMatrixCastInjective ((hMapMul4 ..).trans (Eq.trans (by
    rw [show LinearGroup.queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) from LinearGroup.adjoint_map_ringHom D.L (Int.castRingHom ℚ) x, hm, ← LinearGroup.int_cast_mulVec_rat]
    exact congrArg (· * _) (LinearGroup.adjoint_map_ringHom D.L (Int.castRingHom ℚ) _).symm) (hMapMul4 ..).symm))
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
