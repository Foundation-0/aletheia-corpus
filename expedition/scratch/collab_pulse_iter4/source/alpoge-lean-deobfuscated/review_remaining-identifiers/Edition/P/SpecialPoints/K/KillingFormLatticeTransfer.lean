/- Reading edition
Relates conjugated integral matrices to a rational idempotent preserving the Killing form,
and assembles many structural hypotheses into a column transfer statement from rank
embeddings.
-/

import P.SpecialPoints.C.ComplexityBoundBookkeeping
import P.PureShimura.C.CongruenceLevelTransfer
import P.SpecialPoints.A.AckermannBoundMonotonicity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms)
open Setup6 (standardProductBasis constantLift scale2 segmentProfile toPoint2)
variable {F : ℕ → ℕ} {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {N : ℕ} {v : SquareMatrix D.n ℤ}

theorem consequence_of_common_and_shared (p : φᵀ * killingMatrix2 D.L ℚ * (φ * ψ) = φᵀ * killingMatrix2 D.L ℚ) (hPos13 : 0 < N) (e : v.map (Int.cast : ℤ → ℚ) = (N : ℚ) • (φ * ψ)) {η : IntGL D.n}
    (a : IsAut2 D.L D.y₀ η) : D.IsCellProjection ((pushforwardImage φ).map (queryKey η).mulVecLin) N (η.1 * v * η⁻¹.1) := ⟨hPos13, fun x => by
  rw [show matrixCentralizer ((η.1 * v * η⁻¹.1) *ᵥ x) = (queryKey η * (N : ℚ) • (φ * ψ) * queryKey η⁻¹) *ᵥ matrixCentralizer x from funext fun i =>
    ((Int.castRingHom ℚ).map_mulVec _ _ i).trans (by rw [Matrix.map_mul, Matrix.map_mul, ← e]; rfl)]
  refine ⟨⟨_, ⟨(N : ℚ) • ψ *ᵥ queryKey η⁻¹ *ᵥ matrixCentralizer x, trivial, rfl⟩, ?_⟩, ?_⟩
  · simp only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec, mulVec_smul]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact trace_zero_on_real_span (augmentedCoords η).1 (cast_matrix_preserves_killing a) killing_matrix_transpose p _ _ w⟩

theorem holds (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (red : PureShimura2.AdaptedPolynomialBasis) (periodLinearMap : PureShimura2.F.FiniteTranslatesMeetingReducedSet) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
    (fg : ModularFunctionBounds.ProjectiveEmbeddingFromForms) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (g : MonotoneWithAckermannLowerBound F) (gatherAt : AdaptedPolynomialBasis F) : ColumnTransferFromRankEmbeddings F := fun H D φ R rowJet rowBound s' s sq b em B t M lv => by
  obtain ⟨h, e0, -⟩ := basis_change_eval_wronskian s' s b
  obtain ⟨j, hjSpec, hFirstCond, hSum, hRest⟩ := exists_pullback_automorphic_factor cn tensor2 inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg ModularFunctionBounds.IntegralityLevel2.congruence_level_transfer D H φ R R s s' b
  have e1 := (Nat.div_le_self D.n H.n).trans rowBound.2.1.1
  generalize D.n / H.n = e at h e0 hFirstCond hSum hRest e1
  have n0 : (killingMatrix2 H.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero (R := ℚ) H.mem (((Int.castRingHom ℚ).map_det (killingMatrix2 H.L ℤ)).symm.trans (by rw [z, map_zero]))
  have hq := factorial_mul_mem_int sq
  obtain ⟨ψ, i, p, hd⟩ := exists_left_inverse_bounded_den (κ := killingMatrix2 D.L ℤ) e0 n0 (Matrix.map_injective (Rat.cast_injective (α := ℝ)) (show realMatrix _ = realMatrix _ by
    have k : ∀ D : Datum2, realMatrix ((killingMatrix2 D.L ℤ).map (Int.cast : ℤ → ℚ)) = killingMatrix2 D.L ℝ := fun _ => Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, k]
    exact h.killingMatrix2.trans (by rw [← k]; ext; simp [realMatrix]))) hq
  have t1 := g.mono t
  have t2 := t1.trans (le_apply_of_ground_relation g _)
  have t0 := (le_apply_of_ground_relation g R).trans t2
  have hBigB : ScaleAtLeast65536 (F (F B)) := rowJet.1.trans t0
  have hTransLe := (toF g (Setup6.killing_det_le_ack rowJet.1 ⟨rowJet.2.1.1, fun i k m => Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le (rowJet.2.1.2 i k m))⟩)).trans t2
  have hFactLe : R.factorial ≤ F (F B) := (toF g (j := 1) (toPoint2 rowJet.1 (j := 0) le_rfl)).trans t2
  have hProdLe : e * (killingMatrix2 H.L ℤ).det.natAbs ^ 2 * R.factorial * R.factorial ≤ A 4 (F (F B)) :=
    segmentProfile hBigB (segmentProfile hBigB (segmentProfile hBigB (standardProductBasis (e1.trans t0)) (scale2 hBigB (j := 0) hTransLe (constantLift hBigB (by omega)))) (standardProductBasis hFactLe)) (standardProductBasis hFactLe)
  have hPos13 := mul_pos (mul_pos (mul_pos e0 (pow_pos (Int.natAbs_pos.2 n0) 2)) R.factorial_pos) R.factorial_pos
  generalize e * (killingMatrix2 H.L ℤ).det.natAbs ^ 2 * R.factorial = d at hd hPos13 hProdLe
  generalize R.factorial = q at hq hPos13 hProdLe
  choose v hWitness using fun a c => Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hq a u) (hd u c))
  replace hWitness : (of v).map (Int.cast : ℤ → ℚ) = ((d * q : ℕ) : ℚ) • (φ * ψ) := Matrix.ext fun a c => (hWitness a c).trans (by
    simp only [Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨L, hL⟩ : ∃ L, 2 * (F (F R) * (d * q) ^ 2) + 1 = L := ⟨_, rfl⟩
  have L1 : L ≤ A 8 (F (F B)) := hL.ge.trans (Setup6.ad hBigB (segmentProfile hBigB (constantLift hBigB (by omega))
    (segmentProfile hBigB (standardProductBasis (g.mono t1)) (scale2 hBigB hProdLe (constantLift hBigB (by omega))))) (constantLift hBigB (by omega)))
  have hMLLe : M * L * (d * q) ≤ A 10 (F (F B)) := segmentProfile hBigB (segmentProfile hBigB (standardProductBasis (lv.2.2.trans ((le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _)))) L1) (Setup6.up hProdLe)
  have M0 := mul_pos (mul_pos lv.1 (show 0 < L by omega)) hPos13
  have hMulLe := (lv.2.1.mul_right L).mul_right (d * q)
  have f2 : ∀ {a j}, a ≤ A j (F (F B)) → j ≤ 18 → a ≤ F (F (F (F B))) := fun u w => u.trans ((ack_iterate_mono_index2 w _).trans (ack_le_iterate2 g 2 _))
  have hNestedLe : ∀ B, A 9 (F (F (F (F (F B))))) ≤ hxPolar F B := fun B => (g.le _).trans (ground_iterate_mono_index g (j := 6) (k := 99) (by omega) B)
  obtain ⟨w, r, z, E, V⟩ := em _ (f2 (j := 0) t0 (by omega)) _ ⟨M0, hMulLe, f2 hMLLe (by omega)⟩
  obtain ⟨q', q0, hqBound, hqSpec⟩ := ModularFunctionBounds.IntegralityLevel2.exists_level_compatible_congruence D H φ _ s s' ⟨ModularFunctionBounds.GaloisTransferData.denomBound_mono b.1 t0, b.2.1, b.2.2.1, b.2.2.2.1,
    b.2.2.2.2.1.trans (Nat.cast_le.2 t0), b.2.2.2.2.2⟩ ((Int.natCast_natAbs _).symm.trans_le (Nat.cast_le.2 hTransLe))
  replace hqSpec := fun γ m => (hqSpec _ γ m).imp fun _ u => And.intro (roundedWeight_le_scaled (dvd_mul_left (M * L * (d * q)) 3) u.1) u.2
  have l := ModularFunctionBounds.GradedRelations.grading_rep (D := H) (mul_pos M0 q0) (hMulLe.mul_right q')
  have l' := Subgroup.relIndex_dvd_of_le_left (H.level2 3) (show _ ≤ projectedSubgroup (AuxiliaryBounds φ) (H.level2 M) (D.level2 (M * L * (d * q))) from fun γ m =>
    mem_projectedSubgroup.2 ⟨roundedWeight_le_scaled (((dvd_mul_right M L).mul_right _).mul_right q') m, hqSpec γ m⟩)
  have hBigF : ScaleAtLeast65536 (F (F (F (F (F B))))) := (f2 (j := 0) hBigB (by omega)).trans (le_apply_of_ground_relation g _)
  have hh : H.Hom D φ := ⟨b.2.2.1, b.2.2.2.1⟩
  have hqLe : q' ≤ A 2 (F (F B)) := hqBound.trans (scale2 hBigB (Setup6.ad hBigB (j := 0) le_rfl (constantLift hBigB (by omega))) (constantLift hBigB (by omega)))
  have v1 : (M * L * (d * q) * q') ^ H.n ^ 2 ≤ A 12 (F (F B)) :=
    scale2 hBigB (segmentProfile hBigB hMLLe (Setup6.up hqLe)) (scale2 hBigB (j := 10) (standardProductBasis (rowJet.2.1.1.trans t0)) (constantLift hBigB (by omega)))
  have v2 : e * w + r ≤ A 9 (F (F (F (F (F B))))) := Setup6.ad hBigF (segmentProfile hBigF (j := 7) (standardProductBasis ((f2 (j := 0) (e1.trans t0) (by omega)).trans
    (le_apply_of_ground_relation g _))) (standardProductBasis (le_of_add_le_left E.pos.2.2.2.2))) (standardProductBasis (le_of_add_le_right E.pos.2.2.2.2))
  refine ⟨projectedSubgroup (AuxiliaryBounds φ) (H.level2 M) (D.level2 (M * L * (d * q))), fun _ m => (mem_projectedSubgroup.1 m).1, e * w, r, fun y => j y ^ w • z (realMatrix φ *ᵥ y),
    ⟨⟨fun _ m => roundedWeight_le_scaled lv.2.1 (mem_projectedSubgroup.1 m).1, Nat.pos_of_dvd_of_pos l' l.2.1, ((Nat.le_of_dvd l.2.1 l').trans l.2.2).trans
      ((standardProductBasis ((f2 v1 (by omega)).trans (le_apply_of_ground_relation g _))).trans (hNestedLe B))⟩, v2.trans (hNestedLe B), fun B' u y c => ?_⟩,
    ⟨fun i => swapLabel.2 (And.intro (hSum _ _ w _ hMulLe hqSpec (E.coordForm i)).1 fun γ m y hy => (mem_projectedSubgroup.1 m).2.elim fun δ k =>
      hFirstCond _ w _ hMulLe (E.coordForm i) δ k.1 _ γ (mem_projectedSubgroup.1 m).1 k.2 y hy), mul_pos e0 E.pos.2.2.2.1, fun k f c =>
        exists_const_bound_of_integral (hRest _ w r z _ 3 k f E three_pos c)⟩, fun x hx x' hx' ⟨c, c0, k⟩ => ?_⟩
  · obtain ⟨n, a, a0, a1⟩ := V (F (F (F (F B')))) (ground_iterate_monotone g 4 u) _ ⟨map6 hh c.1, bounded_coords_mono (bounded_coords_map (rowJet.1.trans (t.trans u)) (rowJet.2.1.1.trans (t.trans u))
      (rational_matrix_bound_mono sq (t.trans u)) c.2) ((toF g (j := 2) le_rfl).trans (ground_iterate_mono_index g (j := 1) (k := 4) (by omega) B'))⟩
    have := pow_ne_zero w (hjSpec y c.1.1)
    exact ⟨smul_ne_zero this n, a / j y ^ w, div_ne_zero a0 this, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ this]; exact weight_mono4 (a1 i) ((le_ack_iterate2 9 _).trans (hNestedLe B'))⟩
  obtain ⟨γ, m, k⟩ := E.sep _ (smooth_hypersurfaces_result hh hx) _ (smooth_hypersurfaces_result hh hx') ⟨(j x' ^ w)⁻¹ * (c * j x ^ w), mul_ne_zero (inv_ne_zero (pow_ne_zero w (hjSpec _ hx')))
    (mul_ne_zero c0 (pow_ne_zero w (hjSpec _ hx))), by
      rw [mul_smul, mul_smul]; exact (eq_inv_smul_iff₀ (pow_ne_zero w (hjSpec _ hx'))).2 k⟩
  obtain ⟨η, n, y⟩ := (gatherAt D R rowBound).1 _ (smooth_hypersurfaces_result hh hx')
  have hOrbitEq : ∀ η' ∈ D.level2 3, ∀ x ∈ H.X, act2 η (realMatrix φ *ᵥ x') = act2 η' (realMatrix φ *ᵥ x) → ∀ a c,
      |(η'.1 * of v * η'⁻¹.1) a c| ≤ (F (F R) * (d * q) ^ 2 : ℕ) := fun η' n x hx k a c =>
    ((gatherAt D _ (isBoundedDatum_mono3 rowBound (le_apply_of_ground_relation g R))).2.1 _ _ _ _ y (by
      rw [k, ← ModularFunctionBounds.GradedRelations.reindex_eq_action]
      exact (map_arithmeticAction2 D D _ _ _ (ModularFunctionBounds.GradedRelations.isAutomorphism_of_congruence n) (compatible_of_admissible ⟨smooth_hypersurfaces_result hh hx, (lie_domain_eq_of_admissible s' s b).1.2.1, map_real_span_mem φ ▸ ⟨_, mem_realSpan_top, rfl⟩⟩)).1)
      (consequence_of_common_and_shared p hPos13 hWitness (la n)) a c).trans_eq (by norm_cast)
  have cm := congrArg (Int.castRingHom ℚ).mapMatrix (commutes_of_congruence_and_bounds (((canonical_heights_holds3 D _).1 γ).1 (roundedWeight_le_scaled (hL.dvd.trans ((dvd_mul_left L M).mul_right _)) m)).2
    (hOrbitEq η n x' hx' rfl) (hOrbitEq _ (mul_mem n (roundedWeight_le_scaled hMulLe m)) x hx (by rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ← k])))
  rw [map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix (of v) = _ from hWitness, mul_smul_comm, smul_mul_assoc] at cm
  obtain ⟨δ, u1, hDelta, -⟩ := zeroInitialVariables i hh.1 hd hq (fun g A a e _ x hx => h.eq_of_comp_equiv_symm_eq (Nat.cast_pos.2 e0) (by
    rw [add_zero, ← intertwines_mulVec (show hgZero2 ℝ g * realMatrix φ = realMatrix φ * realMatrix A by rw [← cast_intGL_eq, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, e])]
    exact arithmeticAction_mem_of_terms a (smooth_hypersurfaces_result hh hx))) m (smul_right_injective _ (Nat.cast_ne_zero.2 hPos13.ne') cm)
  exact ⟨δ, mem_projectedSubgroup.2 ⟨roundedWeight_le_scaled (dvd_mul_right M L) u1, γ, m, hDelta⟩, h.inj (k.trans (arithmetic_action_intertwines hDelta x))⟩

end PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
