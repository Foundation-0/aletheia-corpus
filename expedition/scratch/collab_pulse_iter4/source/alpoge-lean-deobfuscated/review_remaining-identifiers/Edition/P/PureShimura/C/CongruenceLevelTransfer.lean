/- Reading edition
Shows that a compatible rational map between irreducible data transfers principal
congruence subgroups with a level scaled by at most (N+2)⁵, and constructs a nonvanishing
factor pulling back automorphic forms.
-/

import P.PureShimura.A.AutomorphyFactorTransfer
import P.PureShimura.K.KillingFormIntegralityCongruence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.IntegralityLevel2
open Matrix PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator)
theorem exists_level_compatible_congruence (D D' : Datum2) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : isIrreducibleDatum D) (s' : isIrreducibleDatum D') (b : AdmissibleExtension D' D p N N)
    (k' : |(killingMatrix2 D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.level2 (M * q), ∃ γ ∈ D.level2 (3 * M), queryKey γ * p = p * queryKey γ' := by
  obtain ⟨q, q0, cartanForm_map_one, hq⟩ := den_dvd_iff_mul_mem_range.1 b.1
  choose P hParam3 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : Datum2, (killingMatrix2 D.L ℤ).det ≠ 0 := fun D z => killing_det_ne_zero (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, hdEq⟩ : ∃ d, d = (killingMatrix2 D.L ℤ).det * (killingMatrix2 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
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
  have i : G * G' = 1 := hMatrixCastInjective ((hMapMul ..).trans ((unique_of_compatible b (fun ω w => by rw [← mul_assoc, hGSpec ω w, mul_assoc, hCombined3 ω w, mul_assoc]) (by simp) (by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.inv2 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end PureShimura2.ModularFunctionBounds.IntegralityLevel2
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding Int)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance domainActionMatrix ActiveKeysBounded)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (realAut_of_intAut map_ofReal movesTo_map_ofReal)
theorem exists_pullback_automorphic_factor (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
    (fg : ProjectiveEmbeddingFromForms) (congruence_level_transfer : LevelCongruenceCompatibility) (D H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : isIrreducibleDatum D) (s' : isIrreducibleDatum H) (b : AdmissibleExtension H D φ N X) :
    ∃ j : Vec2 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.IsAutomorphicForm M w f → ∀ γ ∈ D.level2 M, ∀ M', ∀ γ' ∈ H.level2 M',
      queryKey γ * φ = φ * queryKey γ' → ∀ y ∈ H.X, j (act2 γ' y) ^ w * f (realMatrix φ *ᵥ act2 γ' y) =
        H.idx5 (domainActionMatrix H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (realMatrix φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.level2 M', ∃ γ ∈ D.level2 M, queryKey γ * φ = φ * queryKey γ') →
      D.IsAutomorphicForm M w f → H.IsAutomorphicForm M' (D.n / H.n * w) fun y => j y ^ w * f (reindexRat φ y)) ∧ ∀ M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ M' k f,
        CoordinateRankEmbedding D M w z Δ → 0 < M' → H.IsAutomorphicForm M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (reindexRat φ y) := by
  obtain ⟨h, e0, -⟩ := basis_change_eval_wronskian s' s b
  obtain ⟨u, u1, ⟨-, boundConst, boundExp, hU3⟩, hURest⟩ := exists_intertwining_automorphy_factor s' s b cn k inner_frame_apply_eq_matrix_sum
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.level2 M' → γ ∈ D.level2 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.IsAutomorphicForm M w f → ∀ γ ∈ D.level2 M, ∀ M', ∀ γ' ∈ H.level2 M', queryKey γ * φ = φ * queryKey γ' → ∀ y ∈ H.X,
      u (act2 γ' y) ^ w * f (realMatrix φ *ᵥ act2 γ' y) = H.idx5 (domainActionMatrix H γ') y ^ (e * w) * (u y ^ w * f (realMatrix φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (hURest y m).2.1 γ (lm d g) γ' (((canonical_heights_holds3 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (realMatrix φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have coordForm : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.level2 M', ∃ γ ∈ D.level2 M, queryKey γ * φ = φ * queryKey γ') → D.IsAutomorphicForm M w f →
      H.IsAutomorphicForm M' (e * w) fun y => u y ^ w * f (reindexRat φ y) := fun M M' w f d l a => ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix H).mul_mem (pow_mem u1 w)
        (h.polynomialGrowthFunctions k a.1)) fun y _ => by simp [reindexRat, realMatrix], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (hURest y m).1, law, coordForm, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, hMPos, hAuxPos, hExtraPos, -⟩ := E.pos
  obtain ⟨c, congruence_level_transfer⟩ := congruence_level_transfer D.n
  obtain ⟨q, q0, -, congruence_level_transfer⟩ := congruence_level_transfer D H φ (N + X + (killingMatrix2 H.L ℤ).det.natAbs) le_rfl s s' ⟨GaloisTransferData.denomBound_mono b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (SpecialPointAlgebraicity.grading_rep (mul_pos hMPos q0) (hAuxPos.mul_right q)) (mul_pos e0 hExtraPos) (fun i => GradedRelations.mem_coefficientSpace_iff2.2 (coordForm M _ w _ hAuxPos
    (fun γ' g => (congruence_level_transfer M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.coordForm i))) fun k f F => ?_).2 _ _ k f
      (SpecialPointAlgebraicity.grading_rep (mul_pos three_pos M0) (dvd_mul_right _ _)) (GradedRelations.mem_coefficientSpace_iff2.2 (ModelValuationsAndHeights.K.homogeneous_of_dvd_level F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := exists_congruence_level_lift s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := lie_domain_eq_of_admissible s' s b
  obtain ⟨𝒞, f1, f2, hCombined3⟩ := EntrywiseAnalyticAt.Y.exists_finite_cusp_cover red periodLinearMap cn homogeneous4 bp D (M * K) _ _ (mul_pos hMPos K0) n
  rw [ws] at f2 hCombined3
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, realMatrix φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (realMatrix φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, hWPos, hGBound, ε, ε0, G2⟩ := hCombined3 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((realMatrix φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (realMatrix φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.hCompact2.1
    have c2 : (realMatrix φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, hEtaPos, O, -, hModRel, -, hOProp⟩ := guardedPhi H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := hOProp _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((bounded_frobenius_prime_holds H).1 _ base_point_mem_domain).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) hModRel))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_const_bound_of_integral (E.int _ k₀ _ (mul_pos hMPos K0) (ModelValuationsAndHeights.K.homogeneous_pow3 hGBound w))
    refine ⟨|T| * ((|boundConst| * (1 + |R|) ^ boundExp) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, hXMem, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have hTrans := (trace_transfer s' s b m).1 (p1 ▸ tr :)
    have hGBoundApp := G2 _ x1 _ _ i0 tr
    have hNormEq := congrArg norm ((div_eq_iff (hURest x hXMem).1).2 ((hURest x hXMem).2.2 a a' _ _ y p1 (p2 i0) hTrans))
    have hInvNormLe : ‖(u x)⁻¹‖ ≤ |boundConst| * (1 + |R|) ^ boundExp := (hU3 x hXMem).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have hCApp := hC _ tr.1
    rw [← t2 x hXMem (hModRel ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 hEtaPos).trans_le (p2 i0 j)) hTrans, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← hNormEq, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have hNormNonneg := norm_nonneg (D.idx5 (D.e2 (a.coordVal fun j => I * t j)) (realMatrix φ *ᵥ x))
    generalize ‖D.idx5 _ _‖ = J at hGBoundApp hNormNonneg ⊢
    have hJPowLe : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (realMatrix φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ hWPos.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) hWPos.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hGBoundApp w).trans ((norm_pow _ _).ge.trans (hCApp.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [Siegel2.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hJPowLe (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hInvNormLe w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonical_heights_holds3 H 3).1 _).1 g').1
  have := (hC a ha _ (EntrywiseAnalyticAt.Y.arithmeticAction_mem2 i m) (((hURest y m).2.1 γ (lm (hAuxPos.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.idx5 (domainActionMatrix H γ') y ^ (e * w) • u y ^ w • z (realMatrix φ *ᵥ y) from funext fun j =>
    law M w _ hAuxPos (E.coordForm j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn i m).1)) k)
end PureShimura2.ModularFunctionBounds.logDisc
