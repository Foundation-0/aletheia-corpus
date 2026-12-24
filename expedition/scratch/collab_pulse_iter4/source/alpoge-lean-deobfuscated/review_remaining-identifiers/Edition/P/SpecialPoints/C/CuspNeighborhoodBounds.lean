/- Reading edition
Studies points near cusps given by nilpotent directions, bounding operator images
linearly, building unipotent equivariant translations, controlling imaginary parts by
group action, and proving eventual norm bounds on lifted points.
-/

import P.PureShimura.A.AdaptedProfileSchemeProof
import P.PureShimura.R.RationalActionChartData

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods
open PureShimura2 Matrix Complex Filter Topology Metric PureShimura2.L PureShimura2.Z.Lattice5
open PureShimura2.N (isAutomorphismMatrix movesTo)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
variable {D : Datum2} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (a : D.NilpotentConeData)

theorem center2 {T : SquareMatrix D.n ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (k1_2 : ∀ j, T *ᵥ (fun i => (a.N j i : ℝ)) = ε • fun i => (a.N j i : ℝ)) : ∃ B : ℝ,
    ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y → ‖T *ᵥ y‖ ≤ B + ε * ‖y‖ := by
  obtain ⟨B, hB⟩ := a.rowSchedule
  obtain ⟨U, hU⟩ : ∃ U : Vec2 D.n ℝ →L[ℝ] Vec2 D.n ℝ, ∀ v, U v = T *ᵥ v := ⟨LinearMap.toContinuousLinearMap T.mulVecLin, fun _ => rfl⟩
  refine ⟨‖U‖ * B + ε * B, fun x hx t t0 y ht => ?_⟩
  have b := hB t t0 x hx y ht
  have k2 : U (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = ε • ∑ j, (t j / 2) • fun i => (a.N j i : ℝ) := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hU, k1_2, smul_comm]
  generalize (∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) = S at b k2
  have e1 : T *ᵥ y = U (y + S) - ε • S := by rw [map_add, k2, add_sub_cancel_right, hU]
  have e2 := norm_sub_le (y + S) y
  rw [add_sub_cancel_left] at e2
  have hNormSubLe := norm_sub_le (U (y + S)) (ε • S)
  rw [norm_smul, Real.norm_of_nonneg ε0] at hNormSubLe
  rw [e1]
  linarith [U.le_opNorm_of_le b, mul_le_mul_of_nonneg_left (e2.trans (add_le_add b le_rfl)) ε0]
theorem top {π : Fin 5 → SquareMatrix D.n ℚ} (p1 : ∀ j, π 4 *ᵥ matrixCentralizer (a.N j) = matrixCentralizer (a.N j)) (hStep16 : ∀ i j, π i * π j = if i = j then π i else 0) (s : ℚ) (j) :
    realMatrix (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) *ᵥ (fun i => (a.N j i : ℝ)) = ((s : ℝ) * s)⁻¹ • fun i => (a.N j i : ℝ) := by
  have k : (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) * π 4 = (s * s)⁻¹ • π 4 := by
    rw [Finset.sum_mul, Finset.sum_eq_single 4 (fun b _ hb => by rw [smul_mul_assoc, hStep16, if_neg hb, smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), smul_mul_assoc, hStep16, if_pos rfl,
      show (2 - ((4 : Fin 5).val : ℤ)) = -2 from rfl, _root_.zpow_neg, _root_.zpow_two]
  rw [show (fun i => (a.N j i : ℝ)) = countable_algebraicClosure_rat (matrixCentralizer (a.N j)) from funext fun i => (Rat.cast_intCast _).symm, realMatrix_mulVec_cast, ← p1 j, mulVec_mulVec, k,
    smul_mulVec]
  exact funext fun i => by simp [countable_algebraicClosure_rat]

theorem shift2 (ν : Fin a.m → ℚ) {α : SquareMatrix D.n ℚ} (e : α = 1 + ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) +
    (2 : ℚ)⁻¹ • ad D.L ℚ (∑ j, ν j • fun i => (a.N j i : ℚ)) ^ 2) :
    D.EquivariantBasisChanges D α ∧ ∀ z x y, D.IsAdjointDomainShift (a.coordVal z) x y → D.IsAdjointDomainShift (a.coordVal fun j => z j + ν j) x (realMatrix α *ᵥ y) := by
  have hAdCast : ∀ x : Vec2 D.n ℚ, (Rat.castHom ℂ).mapMatrix (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by
    ext i j; simp [ad, Matrix.sum_apply]
  have e1 : (Rat.castHom ℂ).mapMatrix α = D.e2 (a.coordVal fun j => ν j) := by
    rw [e, map_add, map_add, map_one, Datum2.e2, show (a.coordVal fun j => ν j) = fun i => (((∑ j, ν j • fun i => (a.N j i : ℚ)) i : ℚ) : ℂ) from
      funext fun i => by simp [Datum2.NilpotentConeData.coordVal, Finset.sum_apply], ← hAdCast, ← map_pow]
    congr 1
    ext i j; simp
  have e2 : (realMatrix α).map ofReal = D.e2 (a.coordVal fun j => ν j) := .trans (Matrix.ext fun i j => ofReal_ratCast _) e1
  have hNuSpec := EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift domain_automorphism_properties3 a fun j => ν j
  have hAlphaPreservesX : ∀ y ∈ D.X, realMatrix α *ᵥ y ∈ D.X := fun y hy => by
    obtain ⟨y', h⟩ := a.pos (fun j => ν j) (fun j => by simp) y hy
    exact EntrywiseAnalyticAt.Y.eq_mulVec_of_movesTo_real (g := realMatrix α) (by rw [e2]; exact h) ▸ h.1
  refine ⟨⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det α).2 (Ne.isUnit fun z => hNuSpec.1.ne_zero ?_))).trans (Fintype.card_fin _), rfl,
    fun x => Matrix.map_injective (Rat.castHom ℂ).injective ?_, hAlphaPreservesX⟩, fun z x y h => ⟨hAlphaPreservesX y h.1, ?_⟩⟩
  · rw [← e1, ← RingHom.map_det, z, map_zero]
  · show (Rat.castHom ℂ).mapMatrix _ = (Rat.castHom ℂ).mapMatrix _
    rw [map_mul, map_mul, hAdCast, hAdCast, e1, hNuSpec.2, ← e1]
    exact congrArg (ad D.L ℂ · * _) (funext fun i => ((Rat.castHom ℂ).map_mulVec α x i).symm)
  have c : D.e2 (a.coordVal fun j => ν j) * D.complexAdjoint y = D.complexAdjoint (realMatrix α *ᵥ y) * D.e2 (a.coordVal fun j => ν j) := by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ← EntrywiseAnalyticAt.Y.realMatrix_mulVec_ofReal, e2]; exact hNuSpec.2 _
  rw [show (fun j => z j + ν j) = (fun j => (ν j : ℂ)) + z from add_comm z _, (domain_automorphism_properties3 D).2.1, ← EntrywiseAnalyticAt.Y.realMatrix_mulVec_ofReal, e2, ← mulVec_mulVec,
    ← mulVec_sub, mulVec_mulVec, show D.bracket2 (realMatrix α *ᵥ y) * D.e2 (a.coordVal fun j => ν j) = D.e2 (a.coordVal fun j => ν j) * D.bracket2 y by
      rw [Datum2.bracket2, Datum2.bracket2, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq,
        ← mul_assoc, c, mul_assoc, mul_assoc, c], ← mulVec_mulVec, h.2]

include cn
theorem exists_cusp_parameter_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ D.X, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x y →
    ∀ h, hasFamilySizeWithAdvice D h → (∀ j, ∃ i, 1 ≤ |(h *ᵥ fun i => (a.N j i : ℝ)) i|) → ∀ j, t j ≤ K * (1 + ‖h *ᵥ y‖) := by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, hEPos, hE⟩ := nilpotent_norm_bound_by_projection (D := D)
  have hCoNormLe : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hCoNormLe _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  refine ⟨1 + D.n * C * (E * C), le_add_of_nonneg_right K0, fun x hx t t0 y ht h hYSpec hi j => ?_⟩
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', hGReal, ra', e, hg⟩ := exists_inverse_pair_moving_base ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [harm.ad_mulVec_eq_conj ra'.1.2 e']
    exact conj_cube_nilpotent e (by rw [EntrywiseAnalyticAt.Y.ad_intCast3, ← map_pow, pow_three', (a.stabilizer_proj_eq_of_cond_indep j j j).2, map_zero])
  have hAdCubeZero : ad D.L ℂ (permutationTags (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complexify]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (norm_le_div_of_exists_on_ball hCoNormLe hAdCubeZero z (additional_joint_input_proof a t0 hx hGReal ra' e' (by rw [hg]; exact ht) j)) hEPos.le)
  obtain ⟨i, hi⟩ := hi j
  have r := fun i j => (h2 _ (familySize_mul hYSpec hGReal) i j).1
  rw [← mulVec_mulVec, hg] at r
  have k := abs_mulVec_le r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have k2 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖h *ᵥ y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖h *ᵥ y‖) / t j by ring, one_le_div₀ z] at k2
  linarith [norm_nonneg (h *ᵥ y)]

theorem translateWitt {c : ℝ} (h : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ∃ y, D.IsAdjointDomainShift (a.coordVal z) x y) (t : ℝ) : ∀ᶠ u : ℝ in atTop,
    ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ c * (z j).im) → ‖z‖ ≤ t → ∀ y, D.IsAdjointDomainShift (a.coordVal z) x y →
      ‖y‖ ≤ u ∧ ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ≤ u ∧ 1 ≤ u * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ := by
  obtain ⟨C, c', h1, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h1 _ EntrywiseAnalyticAt.P.base_point_mem_domain).2.2.2.2
  have matrixCentralizer : Continuous fun z => D.e2 (a.coordVal z) := EntrywiseAnalyticAt.P.e2_mulVec_basepoint.comp (by unfold Datum2.NilpotentConeData.coordVal; fun_prop)
  have Q : IsCompact (a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im})) := a.hCompact2.1.prod
    ((isCompact_closedBall 0 t).inter_right (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)))
  have hQ : ∀ p ∈ a.K ×ˢ (closedBall 0 t ∩ ⋂ j, {z : Fin a.m → ℂ | -1 ≤ c * (z j).im}), p.1 ∈ D.X ∧ ∃ y, D.IsAdjointDomainShift (a.coordVal p.2) p.1 y :=
    fun p m => ⟨a.hCompact2.2 m.1, h _ m.1 _ (Set.mem_iInter.1 m.2.2)⟩
  have hContinuousAux : ∀ G : Vec2 D.n ℂ × (Fin a.m → ℂ) → SquareMatrix D.n ℂ, Continuous G →
      ContinuousOn (fun p : Vec2 D.n ℝ × _ => ‖D.idx5 (G (D.co D.y₀ p.1, p.2)) p.1‖) _ := fun G g =>
    ((((continuous_const.matrix_mul g).matrix_mul (EntrywiseAnalyticAt.P.e2_mulVec_basepoint.comp continuous_fst)).matrix_mul continuous_const).add
      continuous_const).matrix_det.norm.comp_continuousOn
        ((((bounded_frobenius_prime_holds D).1 _ EntrywiseAnalyticAt.P.base_point_mem_domain).1.comp continuousOn_fst fun p m => (hQ p m).1).prodMk continuousOn_snd)
  have c1 := hContinuousAux (fun p => D.e2 (a.coordVal p.2)) (matrixCentralizer.comp continuous_snd)
  have c2 := hContinuousAux (fun p => D.e2 (-star p.1) * (D.e2 (a.coordVal (-p.2))).map star * D.e2 (a.coordVal p.2))
    (((EntrywiseAnalyticAt.P.e2_mulVec_basepoint.comp continuous_fst.star.neg).matrix_mul ((matrixCentralizer.comp continuous_snd.neg).matrix_map continuous_star)).matrix_mul
      (matrixCentralizer.comp continuous_snd))
  have k : ∀ x ∈ D.X, ∀ z y, D.IsAdjointDomainShift (a.coordVal z) x y → 0 < ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ∧ blockMinGram D y * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ 2 =
      ‖D.idx5 (D.e2 (-star (D.co D.y₀ x)) * (D.e2 (a.coordVal (-z))).map star * D.e2 (a.coordVal z)) x‖ := fun x hx z y q => by
    obtain ⟨u, -, v⟩ := (cn D).1 _ (EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift domain_automorphism_properties3 a z) x hx y q
    have i : (D.e2 (a.coordVal (-z))).map star * (D.e2 (a.coordVal z)).map star = 1 := (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans (by
      rw [← (domain_automorphism_properties3 D).2.1 a (-z) z, neg_add_cancel, show a.coordVal 0 = 0 by simp [Datum2.NilpotentConeData.coordVal], EntrywiseAnalyticAt.Y.e2_zero3]
      exact Matrix.map_one _ (map_zero _) (map_one _))
    rw [inv_eq_left_inv i] at v
    exact ⟨norm_pos_iff.2 u, v⟩
  obtain ⟨U, hU⟩ := Q.bddAbove_image (((continuousOn_const (c := C)).mul (c1.pow 2)).div c2 (fun p m => (hQ p m).2.elim fun y q =>
    ((mul_pos (h1 y q.1).1 (pow_pos (k _ (hQ p m).1 _ _ q).1 2)).trans_eq (k _ (hQ p m).1 _ _ q).2).ne') |>.add c1 |>.add
      (c1.inv₀ fun p m => (hQ p m).2.elim fun y q => (k _ (hQ p m).1 _ _ q).1.ne'))
  filter_upwards [eventually_ge_atTop U] with u l x hx z hOneLeZ2 dvd_of_hat_eq_zero y q
  have b : C * _ ^ 2 / _ + _ + _⁻¹ ≤ u := (hU ⟨(x, z), ⟨hx, mem_closedBall_zero_iff.2 dvd_of_hat_eq_zero, Set.mem_iInter.2 hOneLeZ2⟩, rfl⟩).trans l
  obtain ⟨k1_2, k2⟩ := k x (a.hCompact2.2 hx) z y q
  obtain ⟨g1, -, g2, -⟩ := h1 y q.1
  beta_reduce at b
  rw [← k2, mul_div_mul_right _ _ (pow_pos k1_2 2).ne'] at b
  have := (le_div_iff₀ g1).2 g2
  have i := inv_pos.2 k1_2
  exact ⟨by linarith, by linarith [norm_nonneg y], (div_le_iff₀ k1_2).1 (by rw [one_div]; linarith [norm_nonneg y])⟩

end PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods
