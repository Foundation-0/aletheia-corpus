/- Reading edition
Establishes a linear constant 8n+4 for a theta property from the dimension formula, and a
nearby fixed point statement with constant 400 using period membership.
-/

import P.PureShimura.P.PlaneNormsAndCayleyDistances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.GrowthHypothesis
open Matrix Complex Finset PureShimura2.L
open SubdataAndModularForms (hPolar domainSeparation rho2 ModelDimensionFormula NumericalBounds NumericalDomainBounds)
open EntrywiseAnalyticAt (tensor2)
open NormedSpace (exp)
section
variable {n : ℕ} {L : LieLattice2 n} {y b : Vec2 n ℝ} {N : Seminorm ℝ (Vec2 n ℝ)}
end
variable {D : Datum2} {x y : Vec2 D.n ℝ}
theorem theta_linear_bound_holds (hkLe3 : ModelDimensionFormula) : NumericalDomainBounds := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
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
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.monoElt v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩
theorem nearby_fixed_point_constant : SubdataAndModularForms.UniqueFixedPointNearby := fun _ => ⟨400, by norm_num, fun D _ x hx v hVSpec => by
  have h := mem_periods_of_mem_domain hx
  obtain ⟨N, m⟩ := exists_plane_norm h
  have e : ∀ v, domainSeparation D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have hNormSubNonneg := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := le_of_sq_le_sq_nonneg4 (by rw [e] at hVSpec; push_cast at hVSpec; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := rho_bounds hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ extendModuli D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [dot_extendModuli_mulVec_eq, involution_mulVec_self, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, hNegPairingLe⟩, hMin⟩ := (hCompact2 (hodgeMetric_posDef2 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)})
    ((hermitianDomain_complexModel_eq_image D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := mem_periods_of_mem_domain hy
  have y2 := H y hy hNegPairingLe
  have hAdYVZero : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (killing_det_ne_zero h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) = 0 := WellFormed.linear_comm_eq_zero_of_exp_minimum (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← ad_smul]
      refine (congrArg (fun z => -(z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => hMin ⟨exp_ad_mem_hermitianDomain _ hy, o⟩) hNegPairingLe.trans
    rwa [mul_one, mul_zero, add_zero, ad_mul_vec_antisymm, neg_dotProduct, neg_neg, killing_ad_mulVec_left, neg_eq_zero, dotProduct_comm] at this)
  have hAdVYZero : ad D.L ℝ v *ᵥ y = 0 := by rw [ad_mul_vec_antisymm, hAdYVZero, neg_zero]
  obtain ⟨N', m'⟩ := exists_plane_norm h'
  have hNormSubLeHalf : N' (y - v) ≤ 1 / 2 := le_of_sq_le_sq_nonneg4 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.composeLeft y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have hAdKerInclusion : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.monoElt (y - v) (ad D.L ℝ y *ᵥ w)
    rw [ad_sub, sub_mulVec, base_scale_input v, hAdVYZero, z, ad_zero, zero_mulVec, mulVec_zero, add_zero, sub_zero, ad_mul_vec_antisymm, map_neg_eq_map,
      (m'.pp _ (isOdd_ad_self h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ hAdVYZero⟩, hAdKerInclusion⟩
  obtain ⟨b, k, rfl⟩ := exists_shift_eq hz hy
  have t : twistMatrix D.L y *ᵥ (twistedBlock D.L y b - y) = twistedBlock D.L y b - y := by
    rw [mulVec_sub, involution_mulVec_self, twistMatrix, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAdKerInclusion _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (twistMatrix D.L y *ᵥ ·) (shifted_block_identity2 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (isAut_involution h'.1).monoElt, t, show twistMatrix D.L y *ᵥ b = -b from k.1, involution_mulVec_self, ad_neg,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • shifted_block_identity2 k⟩
end PureShimura2.GrowthHypothesis
