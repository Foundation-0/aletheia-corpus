/- Reading edition
Combines slot degree growth bounds with period lattice realization inputs concerning
addition, clearing denominators, minimality, and monicity to derive the required
realization condition.
-/

import P.Heights.P.PeriodRepresentationsAndHeightTransfer
import P.Heights.D.DenominatorScalingAndPolynomialRoots
set_option autoImplicit false

open Transcendence.K PeriodLatticeRealization PeriodLatticeRealization.UniformExplicitBoundsForm in
theorem CanonicalHeights2.P.realization_of_degree_and_period_data (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (tr : PeriodLatticeRealization.TorsionValueHeightBound) (add : PeriodLatticeRealization.UniformExplicitBoundsForm.additionCertificateStatement) (clear : PeriodLatticeRealization.UniformExplicitBoundsForm.DenominatorClearingStatement)
    (least : PeriodLatticeRealization.UniformExplicitBoundsForm.separableRelationStatement) (monic : PeriodLatticeRealization.UniformExplicitBoundsForm.integralSpecializationStatement) : CanonicalHeights2.BoundedIntegralThetaChartData := by
  intro _ G M L _ z hi M0 hM f fr
  have h0 := Height.logHeight_nonneg z.y
  obtain ⟨x, hxSpec, hx⟩ := tr G 4 M L z M0 (Dvd.dvd.trans (dvd_mul_right _ _) hM) 0
  have t0 : scaledShiftPoint M (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 := by
    unfold scaledShiftPoint
    rw [show localShiftPoint (0 : (Fin G → ℤ) × (Fin G → ℤ)) = 0 from Prod.ext (funext fun _ => Int.cast_zero) (funext fun _ => Int.cast_zero), smul_zero]
  rw [t0, hi] at hxSpec
  obtain ⟨d, d0, hd⟩ := CanonicalHeights2.P.DenominatorScaling.exists_integral_scale_of_house_bound x hx (clear L _ x).1
  obtain ⟨m, m0, hm, hmBound⟩ := (clear L _ fun b => d * x b).2 _ (mul_nonneg zero_le_two h0) hd
  obtain ⟨S, T, hSMem, hTMem, hA⟩ := add G z.Ω (fun b => ((d * x b : L) : CanonicalHeights2.Q)) m z.siegelProof (CanonicalHeights2.P.DenominatorScaling.rep _ d0 hxSpec)
    fun b => ⟨(hd b).1.map (algebraMap L CanonicalHeights2.Q).toIntAlgHom, fun e => hmBound b fun e' => e (congrArg Subtype.val e')⟩
  choose v hVProp9 hWitness ev using fun i => least G M L z hi M0 hM f i fr
  choose c c0 hc using fun i => CanonicalHeights2.P.DenominatorScaling.exists_integral_scale_of_house_bound (v i) (hWitness i) (clear L _ (v i)).1
  have e : ∀ i, relationPolynomial2 (fun w => c i * v i w) = Polynomial.C (MvPolynomial.C (c i : CanonicalHeights2.Q)) * relationPolynomial2 (v i) := fun i =>
    CanonicalHeights2.P.DenominatorScaling.rel (algebraMap L CanonicalHeights2.Q) (c i) (v i) _
  have s := fun i => CanonicalHeights2.P.DenominatorScaling.nat_degree_pos_and_separable_C_mul (d := MvPolynomial.C (c i : CanonicalHeights2.Q)) (MvPolynomial.C_ne_zero.2 fun q => c0 i (Subtype.ext q)) (hVProp9 i)
  obtain ⟨u, n, n0, hn, hE⟩ := monic L _ G _ _ _ (fun i w => c i * v i w) le_rfl (by positivity) fun i => ⟨(e i).symm ▸ s i, hc i⟩
  have cd : Fintype.card (LayeredIndex (Fin G) 4) = 4 ^ G * 4 ^ G := by simp
  have hT := (CanonicalHeights2.P.DenominatorScaling.exists_aux_bound_of_ack_estimates (G := G) le_rfl).trans (slot_degree_growth_bounds.2.2.1 0 G (G + 16) (le_trans (Nat.add_le_add_left (by norm_num) G) (slot_degree_growth_bounds.2.1 0 G)))
  rw [← cd, zero_add] at hT
  generalize CanonicalHeights2.slotDegree 1 G = τ at hT ⊢
  refine ⟨4 ^ G * m ^ 2 * n, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m0)) n0, CanonicalHeights2.P.DenominatorScaling.log_scaled_denominator_le Module.finrank_pos h0 m0 n0 hT hm hn,
    ⟨S, fun t a => n * T t a, hSMem, fun t a => (isIntegral_natCast n).mul (hTMem t a), fun b b' => (hA b b').imp fun y hy => ⟨hy.1, fun t => CanonicalHeights2.P.DenominatorScaling.extendedGroupLaw n (hy.2 t)⟩⟩,
    u, _, _, fun i => ⟨⟨(hE i).monic, (hE i).degree, (hE i).theta_mem_integral, CanonicalHeights2.P.DenominatorScaling.coordWeight _ (hE i).leading, ?_⟩, fun b hb => ?_⟩⟩
  · obtain ⟨a, b, r, h1, h2, h3⟩ := (hE i).simple
    exact ⟨a, b, r, h1, h2, CanonicalHeights2.P.DenominatorScaling.coordWeight _ h3⟩
  · have := CanonicalHeights2.P.DenominatorScaling.exists_root_of_pow_eq (s i).1 _ (ev i b hb)
    rw [← e i] at this
    exact this
