/- Reading edition
Establishes a local linear combination formula for theta functions on a nonempty domain
under the prescribed period and field hypotheses at levels divisible by eight.
-/

import P.AdditionalResults.D.DualIntermediateHubJoin
import P.Periods.G.GaloisActionOnThetaValues
import P.Periods.F.FixedFieldRegularFunctionDescent

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Filter Topology ArithmeticCore.AbelianHeights2 AlgebraicGeometry

theorem exists_local_theta_linear_combination : ThetaRatioFunctionExpansion := by
  intro M hM hBound K _ A σ Ω U t u N s ⟨x, hN, ker⟩ L _ _ _ ι i y hi hy hyProp c
  obtain ⟨e, he⟩ : ∃ e : AlgNumbers →+* ℂ, ∀ z, e (ι z) = i z := by
    let _ := i.toAlgebra
    let _ := ι.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : IsScalarTower ℚ L AlgNumbers := .of_algebraMap_eq' (Subsingleton.elim _ _)
    have : Algebra.IsAlgebraic L AlgNumbers := .tower_top (K := ℚ) L
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[L] ℂ).commutes⟩
  obtain rfl : e.comp (algebraMap K AlgNumbers) = σ :=
    hi ▸ RingHom.ext fun z => (congrArg e (ι.commutes z)).symm.trans (he _)
  let B : AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : IsNormalizedExponential (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : CellAssignment Ω := s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let j : V (Fin A.dim) →+ KernelTestBounds B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ remaining_condition Ω a) := by rw [← hP]; rfl
  have principal (l) : j (localShiftPoint l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_int_eq_fromCols_mulVec Ω (Sum.elim l.1 l.2)⟩)
  have tr : ExplicitRepresentation B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_int_eq_fromCols_mulVec, ← hP] at q
    exact mem_lattice_iff_eq_integral_shift.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_eq_integral_shift.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let T := ((LinearEquiv.smulOfNeZero ℂ _ _ (inv_ne_zero M₀)).trans
    (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit))).toContinuousLinearEquiv
  have ne := theta_series_ne_zero s (zeroCharacteristic hM)
  have diff := differentiable_theta_series (M := M) s
  obtain ⟨n, a, O, f, hfSpec, h⟩ := exists_regular_function_expression x i ((diff c).comp T.symm.differentiable)
    ((diff (zeroCharacteristic hM)).comp T.symm.differentiable)
    (fun q => ne (funext fun z => by simpa using congrFun q (T z))) fun τ z hτ q => by
      rcases eq_or_ne A.dim 0 with g₀ | g₀
      · obtain rfl : c = zeroCharacteristic hM := by ext k <;> exact absurd k.2 (by omega)
        rcases eq_or_ne (((thetaSeries M Ω · (zeroCharacteristic hM)) ∘ T.symm) z) 0 with o | o
        exacts [by rw [o, div_zero, map_zero], by rw [div_self o, map_one]]
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := by
        rw [show z = ι (algebraMap K L ⟨z, m⟩) from (ι.commutes ⟨z, m⟩).symm, he, hτ]
      have fixed (Q) (o : (4 * M ^ 2) • Q = 0) : conjugateMap B hσ Q = Q := by
        obtain ⟨γ, hγ⟩ := exists_restriction_to_algebraic e hσ
        obtain ⟨Q, rfl⟩ := exists_geometric_torsion_lift (torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl (by positivity) o
        exact ((FixingAutomorphisms.map_map_of_comp_eq2 rfl _ _ (comp_embedding_eq_of_fixes hσ) Q).trans (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (show γ • Q = Q from hyProp (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
            (fun z => e.injective ((hγ _).symm.trans (by rw [he, hτ]))) Q
            (map_injective_of_field B e rfl (((CoordinateFamily.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨r, hr⟩ := exists_sqrt_neg_one_of_theta_point g₀ s hM.ne' (.trans (by decide) hBound) hy
      obtain ⟨phase, k⟩ := galois_action_theta_conjugate tr principal hM.ne' hBound (eighth_root_fixed_of_torsion_fixed g₀ tr principal hσ (hr ▸ hτ r) fun Q o =>
        fixed Q (hBound.elim fun k q => by rw [q, show 4 * (8 * k) ^ 2 = 256 * k ^ 2 by ring, mul_nsmul, o, nsmul_zero])) fixed
      obtain ⟨z, rfl⟩ := T.surjective z
      obtain ⟨b, hb⟩ := P.surjective ((M : ℂ)⁻¹ • z)
      rw [hP] at hb
      obtain ⟨d, hd⟩ := k b b (Hypotheses.CoordinateFamily.ext (by rw [hj, hb]; exact q))
      obtain ⟨κ, hKappaInj, hκ⟩ := exists_common_theta_series_factor (M := M) s ((M : ℝ) • b)
      have v (c) : thetaSeries M Ω z c = κ * thetaCharacteristicPhase c * scaledTranslatedThetaChar M Ω b c := by
        rw [Transcendence.K.scaledTranslatedThetaChar, ← theta_const_eq_translate s, ← hκ, periodMap_smul, hb, Complex.ofReal_natCast, smul_inv_smul₀ M₀]
      have d₀ : d ≠ 0 := fun o => (theta_level_projective_immersion s (even_iff_two_dvd.2 (.trans (by decide) hBound)) hM.ne').2
        (remaining_condition Ω b) (funext fun c => by simpa [o] using congrFun hd c)
      simp only [Function.comp, T.symm_apply_apply, v, s.shifted_eq_exp_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        mul_div_mul_left _ _ hKappaInj, mul_left_comm (thetaCharacteristicPhase _), mul_div_mul_left _ _ (PiIExponential.ex_ne_zero _), map_div₀, map_mul,
        phase, congrFun hd, mul_div_mul_left _ _ d₀]
  refine ⟨n, a, fun k => (A.toOver.left.germToFunctionField O).hom (f k), fun V₀ o ⟨z₀, m⟩ =>
    ⟨fun k z => ev (CoordinateFamily.schemeHom (A := B) (u (T z))) O (f k),
      V₀ ∩ {z | thetaSeries M Ω z (zeroCharacteristic hM) ≠ 0} ∩
      T ⁻¹' {w | ⊤ ≤ CoordinateFamily.schemeHom (A := B) (u w) ⁻¹ᵁ O}, fun _ q => q.1.1, ?_, ?_,
      fun k => ⟨O, hfSpec, f k, rfl, fun z q => ⟨q.2, rfl⟩⟩,
      fun z q => ?_⟩⟩
  · exact (o.inter (isOpen_ne_fun (diff _).continuous continuous_const)).inter ((x.holomorphic O 0).1.preimage T.continuous)
  · obtain ⟨z, q⟩ : ∃ z, z ∈ V₀ ∧ thetaSeries M Ω z (zeroCharacteristic hM) ≠ 0 := by
      by_contra! q
      exact ne ((CompactHolomorphicControl.analyticOnNhd_of_differentiableOn isOpen_univ (diff _).differentiableOn).eq_of_eventuallyEq analyticOnNhd_const
        (eventually_of_mem (o.mem_nhds m) q))
    obtain ⟨w, p, q⟩ := ((frequently_point_mem_nonempty_open x (hfSpec.elim fun v => ⟨v.1, v.2⟩) (T z)).and_eventually
      (((o.inter (isOpen_ne_fun (diff (zeroCharacteristic hM)).continuous
        (continuous_const (y := 0)))).preimage T.symm.continuous).mem_nhds
        (by rw [Set.mem_preimage, T.symm_apply_apply]; exact q))).exists
    exact ⟨T.symm w, q, by rw [Set.mem_preimage, T.apply_symm_apply]; exact p⟩
  · have := h (T z) q.2
    simp only [Function.comp, T.symm_apply_apply] at this
    rw [thetaRatio3, this, mul_div_cancel_left₀ _ q.1.2]
    rfl

end PeriodLatticeRealization
