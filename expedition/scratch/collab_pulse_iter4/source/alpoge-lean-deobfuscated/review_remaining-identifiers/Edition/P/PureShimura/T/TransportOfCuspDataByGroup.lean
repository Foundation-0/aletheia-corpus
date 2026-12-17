/- Reading edition
Transports cusp data along integral automorphisms, checks compatibility of shifts and
active key bounds, and derives finite generation from a finite cusp cover statement.
-/

import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.P.PeakingSeriesAndChartCoverHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.Y
open Matrix Complex Filter Topology Metric
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties)
open PureShimura2.N.ComplexStructureProjections (mul_mem12)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)
open PureShimura2.L (hgZero2 cast_integral_matrix_inv_products cast_integral_matrix_mul ad_mul_vec_eq_conjugate)
variable {D : Datum2} {γ : IntGL D.n}

theorem arithmeticAction_mul2 (γ δ : IntGL D.n) (x : Vec2 D.n ℝ) : act2 γ (act2 δ x) = act2 (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (cast_integral_matrix_mul γ δ).symm)
theorem arithmeticAction_one5 (x : Vec2 D.n ℝ) : act2 1 x = x := (congrArg (· *ᵥ x) L.cast_integral_matrix_one).trans (one_mulVec x)
theorem arithmeticAction_mem2 (h : IsAut2 D.L D.y₀ γ) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) : act2 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem e2_conj_integral (h : IsAut2 D.L D.y₀ γ) (Z : Vec2 D.n ℂ) : D.e2 (domainActionMatrix D γ *ᵥ Z) * domainActionMatrix D γ = domainActionMatrix D γ * D.e2 Z := by
  have e : ad D.L ℂ (domainActionMatrix D γ *ᵥ Z) * domainActionMatrix D γ = domainActionMatrix D γ * ad D.L ℂ Z := ((integral_automorph_props h).1.2 Z).symm
  rw [Datum2.e2, Datum2.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem sum_smul_integral_mulVec (R : Type) [CommRing R] (γ : IntGL D.n) {m : ℕ} (N : Fin m → Vec2 D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = hgZero2 R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem shift_transport_automorph (idealUnit : domainAutomorphismProperties) (h : IsAut2 D.L D.y₀ γ) (a : D.NilpotentConeData) (z : Fin a.m → ℂ) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X)
    (t : D.IsAdjointDomainShift (a.coordVal z) x y) : isAutomorphismMatrix D (D.e2 (domainActionMatrix D γ *ᵥ a.coordVal z)) ∧ D.IsAdjointDomainShift (domainActionMatrix D γ *ᵥ a.coordVal z) (act2 γ x) (act2 γ y) := by
  have a1 : isAutomorphismMatrix D (D.e2 (domainActionMatrix D γ *ᵥ a.coordVal z)) := by
    rw [← mul_nonsing_inv_cancel_right (domainActionMatrix D γ) (D.e2 _) (integral_automorph_props h).1.1, e2_conj_integral h]
    exact mul_mem12 (mul_mem12 (integral_automorph_props h).1 (isAutomorphism_e2_shift idealUnit a z)) (N.ComplexStructureProjections.isAutomorphismMatrix_inv (integral_automorph_props h).1 (mul_nonsing_inv _ (integral_automorph_props h).1.1))
  exact ⟨a1, (rational_action_mul idealUnit hx (integral_automorph_props h).1 ((integral_automorph_props h).2.2 x hx) a1).2
    (e2_conj_integral h _ ▸ (rational_action_mul idealUnit hx (isAutomorphism_e2_shift idealUnit a z) t (integral_automorph_props h).1).1 ((integral_automorph_props h).2.2 y t.1))⟩
theorem translate_compat (idealUnit : domainAutomorphismProperties) (h : IsAut2 D.L D.y₀ γ) (a : D.NilpotentConeData) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (t : D.IsAdjointDomainShift (domainActionMatrix D γ *ᵥ a.coordVal z) (act2 γ x) y) : ∃ y', D.IsAdjointDomainShift (a.coordVal z) x y' ∧ y = act2 γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (chosenPoint_eq idealUnit (arithmeticAction_mem2 h hx) (shift_transport_automorph idealUnit h a z hx t').1 t).symm.trans
    (chosenPoint_eq idealUnit (arithmeticAction_mem2 h hx) (shift_transport_automorph idealUnit h a z hx t').1 (shift_transport_automorph idealUnit h a z hx t').2)⟩
def transportCuspData (idealUnit : domainAutomorphismProperties) (h : IsAut2 D.L D.y₀ γ) (a : D.NilpotentConeData) : D.NilpotentConeData where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := act2 γ '' a.K
  hCompact2 := ⟨a.hCompact2.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => arithmeticAction_mem2 h (a.hCompact2.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  stabilizer_proj_eq_of_cond_indep i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.stabilizer_proj_eq_of_cond_indep i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.stabilizer_proj_eq_of_cond_indep i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [sum_smul_integral_mulVec]; exact (shift_transport_automorph idealUnit h a z m t).2⟩
  rowSchedule := by
    obtain ⟨B, hB⟩ := a.rowSchedule
    refine ⟨‖LinearMap.toContinuousLinearMap (hgZero2 ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [sum_smul_integral_mulVec] at tr ⊢
    obtain ⟨y, t', rfl⟩ := translate_compat idealUnit h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.hCompact2.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (hgZero2 ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem transport_shift_eq (idealUnit : domainAutomorphismProperties) (h : IsAut2 D.L D.y₀ γ) (a : D.NilpotentConeData) (z : Fin a.m → ℂ) :
    (transportCuspData idealUnit h a).coordVal z = domainActionMatrix D γ *ᵥ a.coordVal z := sum_smul_integral_mulVec ℂ γ a.N z
theorem transport_activeKeys (idealUnit : domainAutomorphismProperties) (cn : ProjectiveThetaImageInvariance) (homogeneous4 : automorphicFormsClosure) (h : IsAut2 D.L D.y₀ γ) (h' : IsAut2 D.L D.y₀ γ⁻¹) {a : D.NilpotentConeData} {k f}
    (l : ActiveKeysBounded a k f) : ActiveKeysBounded (transportCuspData idealUnit h a) k (certificateBoxes D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (homogeneous4 D).2.1 (domainActionMatrix D γ⁻¹)
  obtain ⟨R, hR⟩ := (transportCuspData idealUnit h a).hCompact2.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.idx5 (domainActionMatrix D γ⁻¹) (act2 γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (arithmeticAction_mem2 h (a.hCompact2.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (isAutomorphism_e2_shift idealUnit _ z) _ (arithmeticAction_mem2 h (a.hCompact2.2 hx)) y t).2.1 (domainActionMatrix D γ⁻¹)
  have c2 := ((cn D).1 _ (integral_automorph_props h').1 _ (arithmeticAction_mem2 h (a.hCompact2.2 hx)) _ ((integral_automorph_props h').2.2 _ (arithmeticAction_mem2 h (a.hCompact2.2 hx)))).2.1
    (D.e2 (a.coordVal z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (integral_automorph_props h').1 _ t.1 _ ((integral_automorph_props h').2.2 _ t.1)).1
  rw [transport_shift_eq idealUnit h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := translate_compat idealUnit h a hz (a.hCompact2.2 hx) t
  rw [← e2_conj_integral h', mulVec_mulVec, show domainActionMatrix D γ⁻¹ * domainActionMatrix D γ = 1 from (cast_integral_matrix_inv_products γ).2, one_mulVec, c2, arithmeticAction_mul2, inv_mul_cancel,
    arithmeticAction_one5] at c1
  rw [certificateBoxes, arithmeticAction_mul2, inv_mul_cancel, arithmeticAction_one5, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.idx5 _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def FiniteCuspCover : Prop := ∀ (D : Datum2) (M : ℕ) U y, 0 < M → D.TorsionMatrixCompatibility U y → ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧
  (∀ x ∈ D.subspaceSlice U y, ∃ γ ∈ D.level2 M, ∃ a ∈ 𝒞, act2 γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.subspaceSlice U y ∧ (∀ j, matrixCentralizer (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.IsAutomorphicForm M k f ∧ ActiveKeysBounded a k f
theorem finite_cusp_cover_holds (red : AdaptedPolynomialBasis) (idealUnit : domainAutomorphismProperties) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (cn : ProjectiveThetaImageInvariance) (homogeneous4 : automorphicFormsClosure) (bp : finiteCover) : FiniteCuspCover := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.level2 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.level2 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : IntGL D.n, (realMatrix (castMap2 γ)).mulVec = act2 γ := fun γ => by
    rw [show realMatrix (castMap2 γ) = hgZero2 ℝ γ by ext; simp [realMatrix, castMap2]]; rfl
  have hGammaAction := fun γ : D.level2 3 => map_arithmeticAction2 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 hCombined3 using fun p : IntGL D.n × D.level2 3 => bp D M p.1 c _ _ M0 c0 (hGammaAction p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, hTFinite, hImageEq⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : IntGL D.n × D.level2 3 | p.1 ∈ PP ∧ (act2 p.2.1 '' D.subspaceSlice U y ∩ {x | D.IntegralChangeOfBasis p.1 c x}).Nonempty})
    (f := fun p => (p.1, act2 p.2.1 '' D.subspaceSlice U y, hgZero2 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => periodLinearMap D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transportCuspData idealUnit (ib _ p.2.2) '' 𝒞 p, hTFinite.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := hImageEq.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ act2 p.2.1 '' D.subspaceSlice U y = act2 γ '' D.subspaceSlice U y ∧ hgZero2 (ZMod M) p.2.1 = hgZero2 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (act2 γ x) (by rw [← (hGammaAction p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := cast_integral_matrix_mul (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (cast_integral_matrix_inv_products _).2, ← L.cast_integral_matrix_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← arithmeticAction_mul2]
      exact (congrArg (D.IsAdjointDomainShift · _ _) (transport_shift_eq idealUnit (ib _ p.2.2) a _)).mpr (shift_transport_automorph idealUnit (ib _ p.2.2) a _ (a.hCompact2.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨hScaledLe, hTagCapacity, k, f, hTraceLift, hf, l⟩ := hCombined3 p a ha
    refine ⟨?_, fun j => ?_, k, _, hTraceLift, ((homogeneous4 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      transport_activeKeys idealUnit cn homogeneous4 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (hGammaAction p.2).2.1.ge (hScaledLe hx)
      rwa [q, arithmeticAction_mul2, inv_mul_cancel, arithmeticAction_one5]
    · obtain ⟨x, hx, e⟩ := hTagCapacity j
      have : matrixCentralizer ((transportCuspData idealUnit (ib _ p.2.2) a).N j) = hgZero2 ℚ p.2.1⁻¹ *ᵥ matrixCentralizer (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (castMap2 p.2.1).mulVecLin x = hgZero2 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (cast_integral_matrix_inv_products _).2, one_mulVec]
theorem finitely_generated_of_cusp_cover (h : FiniteCuspCover) : FinitelyGeneratedOfDegree2.FiniteMonomialChartCover := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.mem_realSpan_top⟩, fun x hx => (c x hx).2.2⟩

end PureShimura2.EntrywiseAnalyticAt.Y
