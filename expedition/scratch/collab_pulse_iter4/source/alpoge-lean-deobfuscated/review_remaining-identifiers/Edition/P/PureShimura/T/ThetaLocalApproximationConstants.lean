/- Reading edition
Derives explicit linear and quadratic constants for local submodule approximation
properties from a model dimension formula, for all data of bounded dimension.
-/

import P.PureShimura.T.ThetaBaseShiftedBlockEquivariance
import P.SpecialPoints.L.LocalApproximationCoreStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GrowthHypothesis
open Matrix Complex PureShimura2.L
open SubdataAndModularForms (hPolar domainSeparation rho2 ModelDimensionFormula)

theorem local_approximation_linear_bound (hkLe3 : ModelDimensionFormula) (n : ℕ) (D : Datum2) (hn : D.n ≤ n) : PureShimuraBounds2.TorusRealizesGoodSet.hDivMul2 (8 * n + 4) D := fun x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := rho_bounds hx hy (c := 8 * n + 4) (by omega)
  have h := mem_periods_of_mem_domain hy
  obtain ⟨N, m⟩ := exists_plane_norm h
  obtain ⟨N', m'⟩ := exists_plane_norm (mem_periods_of_mem_domain hx)
  have e : ∀ v, hPolar D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, hPolar D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.composeLeft x v).trans ?_, fun T p hTCondition => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [domainSeparation, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((hkLe3 D y hy).2.2.1 x hx).2.2.1, domainSeparation, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t hTCondition, mul_nonneg n0 hTCondition]
  · obtain ⟨b, k, rfl⟩ := exists_shift_eq hx hy
    obtain ⟨A, B⟩ := m.rowSchedule h k
    rw [coord_cayley_eq_residue h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), domainSeparation, e]
    refine (m.residue_partition_sum_mem h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.monoElt v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩

theorem local_approximation_quadratic_bound (hkLe3 : ModelDimensionFormula) (n : ℕ) (D : Datum2) (hn : D.n ≤ n) : PureShimuraBounds2.TorusRealizesGoodSet.LocalStatement (32 * (16 * (n + 1)) ^ 2) D := fun t y ⟨r, _, ty, hy⟩ => by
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
    exact ((cayley_eq_iff (m.scaleChain h (hRCondition _) (hNRLeQuarter _ (by simpa using ha))).1).2 e).symm

end PureShimura2.GrowthHypothesis

theorem PureShimuraBounds2.TorusRealizesGoodSet.Reduction27.hNormHeight2 (hkLe3 : PureShimura2.SubdataAndModularForms.ModelDimensionFormula) : PureShimuraBounds2.TorusRealizesGoodSet.DimensionBoundOfQuadraticLowerBound := fun n R h =>
  ⟨le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h, by nlinarith, 8 * n + 4, by nlinarith, 32 * (16 * (n + 1)) ^ 2, by nlinarith, by omega,
    fun D l => ⟨PureShimura2.GrowthHypothesis.local_approximation_linear_bound hkLe3 n D l, PureShimura2.GrowthHypothesis.local_approximation_quadratic_bound hkLe3 n D l⟩⟩
