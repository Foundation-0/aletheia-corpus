/- Reading edition
Proves comparison bounds for shifted block points under a plane norm and shows homogeneous
symmetries fixing the base point commute with the residue partition and Cayley-type
identities.
-/

import P.PureShimura.P.PlaneNormsAndCayleyDistances
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GrowthHypothesis
open Matrix Complex PureShimura2.L
open SubdataAndModularForms (hPolar domainSeparation ModelDimensionFormula RankStatement)

section
variable {n : ℕ} {L : LieLattice2 n} {y b b' : Vec2 n ℝ} {N : Seminorm ℝ (Vec2 n ℝ)} {t : SquareMatrix n ℝ}
theorem IsPlaneNorm.scaleChain (m : IsPlaneNorm L y N) (h : y ∈ periodPoints2 L) (p : weightAt L y b) (l : N b ≤ 1 / 4) : b ∈ shiftedVertexProduct L y ∧ N (twistedBlock L y b - y) ≤ 2 / 3 := by
  have q : (extendModuli L y)ᵀ = extendModuli L y := (hodgeMetric_posDef2 h).1
  have k : b ∈ shiftedVertexProduct L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (extendModuli L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.monoElt b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (twistedBlock L y b - y))
  rw [← eq_add_of_sub_eq (shifted_block_identity2 k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.monoElt b (twistedBlock L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem IsPlaneNorm.twisted_norm_sub_bounds (m : IsPlaneNorm L y N) (h : y ∈ periodPoints2 L) (p : weightAt L y b) (l : N b ≤ 1 / 4) (p' : weightAt L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (twistedBlock L y b - twistedBlock L y b') ∧ N (twistedBlock L y b - twistedBlock L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.scaleChain h p' l'
  have e : twistedBlock L y b - twistedBlock L y b' - ad L ℝ b *ᵥ (twistedBlock L y b - twistedBlock L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (twistedBlock L y b' - y) := by
    have a := shifted_block_identity2 (m.scaleChain h p l).1
    have a' := shifted_block_identity2 k'
    simp only [ad_sub, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [weightAt, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.monoElt (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.monoElt b (twistedBlock L y b - twistedBlock L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize twistedBlock L y b - twistedBlock L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (twistedBlock L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have hNormSubLe := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at hNormSubLe
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem residue_partition_equivariant (a : harm L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.residue_partition_sum_mem L y b = Lie.residue_partition_sum_mem L y (t *ᵥ b) := by
  rw [Lie.residue_partition_sum_mem, Lie.residue_partition_sum_mem, Lie.monoElt, Lie.monoElt, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2, a.monoElt, e]
theorem cayley_transform_identity (a : harm L t) (e : t *ᵥ y = y) (k : b ∈ shiftedVertexProduct L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ twistedBlock L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((cayley_eq_iff (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.monoElt, e] using this
end

theorem dim {D : Datum2} {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.domainComplexDimension D := by
  have h := mem_periods_of_mem_domain hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (mem_pp_iff_anti_fixed h).2 (odd_realPart_of_eigen_neg_I (eigen_neg_I_of_lowerProj_fixed h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.residue_partition_sum_mem D.L y b, lowerProj_on_negI_eigen (residue_eigen_negI ((mem_pp_iff_anti_fixed h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (odd_realPart_of_eigen_neg_I (eigen_neg_I_of_lowerProj_fixed h w.2)).2
    right_inv := fun b => Subtype.ext (residue_re_eq y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (cayley_param_bijection _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := exp_mul_exp_neg (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(exp_ad_intertwines_ad Y).ad_mulVec_eq_conj i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.domainComplexDimension, complexDimension2, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem localCharts_of_scaled_bounds (hkLe3 : ModelDimensionFormula) : RankStatement := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := mem_periods_of_mem_domain hy
  obtain ⟨N, m⟩ := exists_plane_norm h
  obtain ⟨β₀, hBetaSpec, hBetaRange⟩ := hbMem (hodgeMetric_posDef2 h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace hBetaSpec : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := hBetaSpec
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ hBetaSpec hBetaRange ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] Vec2 D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have hMemRangeBetaIff : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (hBetaSpec ξ)
  obtain ⟨R, hRCondition, hRRecoversBeta⟩ : ∃ R : (Fin d → ℂ) →+ Vec2 D.n ℝ, (∀ a, weightAt D.L y (R a)) ∧ ∀ a, Lie.residue_partition_sum_mem D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => odd_realPart_of_eigen_neg_I (eigen_neg_I_of_lowerProj_fixed h ((hMemRangeBetaIff _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.residue_partition_sum_mem D.L y a = Lie.residue_partition_sum_mem D.L y b → a = b := fun {a b} e => by rw [← residue_re_eq y a, e, residue_re_eq]
  have hRNormBounds : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := hBetaRange a
    rw [← hβ, ← hRRecoversBeta, m.residue_partition_sum_mem h (hRCondition _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      le_of_sq_le_sq_nonneg4 (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have hNRLeQuarter : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(hRNormBounds a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => twistedBlock D.L y (R a), hMemRangeBetaIff, fun a ha => ?_, ⟨by rw [map_zero]; exact (zero_mem_and_eq h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.scaleChain h (hRCondition a) (hNRLeQuarter a ha)
    have hx := (cayley_coordinate_relation hy k).1
    have e := cayley_transform_identity r.1.2 ty k
    rw [xj ((residue_partition_equivariant r.1.2 ty).symm.trans ((hRRecoversBeta a).symm ▸ ((hMemRangeBetaIff _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (cayley_eq_iff k).2 e⟩, (coord_cayley_eq_residue h k).trans (hRRecoversBeta a), fun b hb => ?_⟩
    obtain ⟨l1, hComparisonUpper⟩ := m.twisted_norm_sub_bounds h (hRCondition b) (hNRLeQuarter b hb) (hRCondition a) (hNRLeQuarter a ha)
    obtain ⟨hDiffNormSqLe, hScaledNRDiffLe⟩ := hRNormBounds (b - a)
    obtain ⟨N', m'⟩ := exists_plane_norm (mem_periods_of_mem_domain hx)
    have s : N' (y - twistedBlock D.L y (R a)) ≤ 1 := (le_of_sq_le_sq_nonneg4 ((m'.sq _).trans (((hkLe3 D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.composeLeft (twistedBlock D.L y (R a)) (twistedBlock D.L y (R b) - twistedBlock D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) hComparisonUpper 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.composeLeft y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show domainSeparation D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) hScaledNRDiffLe 2]⟩
  · obtain ⟨b, k, rfl⟩ := exists_shift_eq hx.1 hy
    rw [c0, show domainSeparation D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (twistedBlock D.L y b - y)
    have d1 : N (twistedBlock D.L y b - y) ≤ 1 := le_of_sq_le_sq_nonneg4 (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (twistedBlock D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := cayley_transform_identity r.1.2 ty k
      have e' := (cayley_eq_iff (z := y) k).1 rfl
      have p : weightAt D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (isOdd_iff_ad_sq.1 k.1)
        simp only [harm.monoElt r.1.2, ty, mulVec_neg] at this
        exact isOdd_iff_ad_sq.2 this
      have a := m.monoElt (t *ᵥ b - b) (twistedBlock D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (twistedBlock D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, ad_sub, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [weightAt, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (hMemRangeBetaIff _).2 ⟨lowerProj_on_negI_eigen (residue_eigen_negI k.1), by rw [residue_partition_equivariant r.1.2 ty, tb]⟩
    obtain rfl := xj ((hRRecoversBeta a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((hRNormBounds a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.rowSchedule h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (twistedBlock D.L y (R a) - y)))]
  · have e := cayley_transform_identity (isAut_involution h.1) involution_mulVec_self (m.scaleChain h (hRCondition a) (hNRLeQuarter a ha)).1
    rw [hRCondition a, ← map_neg] at e
    exact ((cayley_eq_iff (m.scaleChain h (hRCondition _) (hNRLeQuarter _ (by simpa using ha))).1).2 e).symm⟩
end PureShimura2.GrowthHypothesis
