/- Reading edition
Derives the existence of Siegel coefficient tests from uniform theta bounds and relations
together with grading level bounds.
-/

import P.SpecialSubvarieties.F.FactorialAndAckermannEstimates

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MvPolynomial
open MixedShimura3 hiding LayeredIndex
open Siegel2 (CoordinateFamily LayeredIndex SymplecticIndex siegelProof thetaConstantAtLevel GradingRep admissibleFamilies)
open MixedShimura2 (co siegelBlockMatrices hSignSq tau2 PreservesUpper UpperIndex)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_one_of_Le le_E_of_le)
open PureShimuraBounds2.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem toPaired (a : OptimalSubvarietyInputs) (go : ZilberPink3.UniformThetaBoundsAndRelations) (mu : GradingLevelBounds) : SiegelTestsExist := fun g M r R lv hR2 => by
  classical
  have G := go g M (lv.mono (by norm_num) le_rfl)
  have l := G.good.grading_rep
  have H : MixedShimura2.ProjectiveTransfer.FiniteCoords := ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth⟩
  have hGood := a.b.hMLeB2 g r M _ _ G.good
  have c0 := fun (T : CoordinateFamily (g + r)) t => MixedShimura2.ProjectiveTransfer.coord_none_eq_thetaNull (M := M) a.b.hB1 (T := T) t
  have m : M ≤ R := (GrowthBounds.le_E 95 M).trans hR2.1
  have hR : ScaleAtLeast65536 R := lv.large_level.mono m
  have g1 : g ≤ R := le_self_add.trans hR2.2
  have r1 : r ≤ R := le_add_self.trans hR2.2
  have M0 := lv.1
  have d0 : ∀ T ∈ siegelBlockMatrices g r, 0 < hDependsY T := fun T t => t.2.2.det_pos
  refine ⟨_, le_E_one_of_Le hR (le_factorial_bound g1 m).mono, ⟨by positivity, fun β h => ?_⟩, ?_, fun T₁ t₁ => ?_, fun T₁ t₁ => ?_⟩
  · obtain ⟨witness, p⟩ := (hGood.mem β).1 h
    obtain ⟨γ₀, b, c, d⟩ := H.exists_scaled_trace_projection witness
    have k : ∀ T ∈ siegelBlockMatrices g r, ∀ s : ℂ, co M (Siegel2.act2 β.1 T) = s • co M T → thetaConstantAtLevel M (Siegel2.act2 γ₀.1 (tau2 T)) = s • thetaConstantAtLevel M (tau2 T) :=
      fun T t s hs => funext fun x => by rw [← H.tau_arithmetic_action d t, ← c0 _ (H.arithmetic_action_mem witness t), hs, Pi.smul_apply, c0 T t]; rfl
    refine ⟨witness, fun T t => (p T t).imp fun s u => ⟨u.2, ?_⟩⟩
    rw [(H.base_ad_cube_mul_vec g r).2.2.1 β witness, H.base_block_eq_of_lift d]
    refine (mu g M _ l).1 γ₀ s _ t.2 (((H.a2 g M _ l).1 γ₀).2 fun τ hτ => ?_) (k T t s u.2)
    obtain ⟨s, x, y⟩ := p _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero)
    have := k _ (H.mem_hom_iff_intertwines hτ 0 isSymm_zero) s y
    rw [H.tau_point_to_model hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  · obtain ⟨C, _, _, _, p, -, -, -, s⟩ := intermediate_bounds_of_final_bound l
    exact ⟨C, fun T t => (s _ t.2).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (c0 T t i)).ge.trans (norm_le_pi_norm _ _)) 4) (d0 T t).le) p)⟩
  · obtain ⟨⟨U, hU, u⟩, w⟩ := hGood.off T₁ t₁
    choose c hc using w
    have hBundle := MixedShimura2.B.ThetaTransformationHypotheses.im_bound_of_growth (r := r) ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.G.f.hTangentLift, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth, a.b.hScaledBasis, a.b.hB1,
      a.b.scaledBound2⟩ G
    have cd := G.good.base.card U hU
    obtain ⟨hPartA, hPartB⟩ := ackermann_bound_ne_zero_le g1 hR2.1
    generalize MixedShimura2.UniformizationLift.coordinateBound g (E 95 M) = N at hBundle hPartA hPartB
    refine ⟨(4 ^ g + Fintype.card (UpperIndex r)) * N, le_E_one_of_Le hR (.mul (.add (.pow .discriminant_estimates_le_bound (.pairSub g1)) (.of_le2 (b := r * r + 1) ?_
      (.add (.mul (.pairSub r1) (.pairSub r1)) .discriminant_estimates_le_bound))) hPartB.mono), ((∏ x ∈ U, X (none, x)) * ∏ o, X (o, c o)) ^ N, .pow (.mul ?_ ?_) N, ?_,
      2 ^ N, fun T t i j => ?_⟩
    · rw [Fintype.card_option]
      exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))
    · simpa [cd] using IsHomogeneous.prod U _ (fun _ => 1) fun x _ => isHomogeneous_X ℂ ((none, x) : PreservesUpper g r M)
    · simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun o _ => isHomogeneous_X ℂ ((o, c o) : PreservesUpper g r M)
    · simpa only [map_pow, map_mul, map_prod, eval_X] using pow_ne_zero N (mul_ne_zero u (Finset.prod_ne_zero_iff.2 fun o _ => hc o))
    simp only [map_pow, map_mul, map_prod, eval_X, norm_pow, norm_mul]
    rw [norm_prod Finset.univ]
    have p1 : ‖∏ x ∈ U, co M T (none, x)‖ ≤ ‖co M T‖ ^ 4 ^ g := by
      rw [norm_prod, ← cd, ← Finset.prod_const]
      gcongr
      exact norm_le_pi_norm _ _
    have p0 := norm_nonneg (∏ x ∈ U, co M T (none, x))
    replace hBundle := fun Y y k k' => hBundle T t U hU Y y k k' i j
    generalize ‖∏ x ∈ U, co M T (none, x)‖ = p at *
    by_cases z : p * ∏ o, ‖co M T (o, c o)‖ = 0
    · rw [z, zero_pow hPartA, mul_zero]; positivity
    replace p0 := p0.lt_of_ne' (left_ne_zero_of_mul z)
    have z0 := fun o => (norm_nonneg _).lt_of_ne' (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul z) o (Finset.mem_univ o))
    have A := (one_le_div p0).2 p1
    have B := fun o => (one_le_div (z0 o)).2 (norm_le_pi_norm (co M T) (o, c o))
    have hProdBound := one_le_prod_of_one_le5 Finset.univ B
    have y2 : 2 ≤ 2 * (‖co M T‖ ^ 4 ^ g / p) * ∏ o, ‖co M T‖ / ‖co M T (o, c o)‖ := by nlinarith
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hBundle _ y2 ((div_le_iff₀ p0).1 (by nlinarith)) fun o =>
      ((div_le_iff₀ (z0 o)).1 ?_).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun c => co M T (o, c)) _) (by linarith))))
      (by positivity)).trans_eq ?_
    · refine le_trans ?_ (le_mul_of_one_le_left (by linarith) (by linarith))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
      exact le_mul_of_one_le_right (by linarith [B o]) (one_le_prod_of_one_le5 _ B)
    · rw [Real.exp_nat_mul, Real.exp_log (by linarith), ← mul_pow, pow_mul, ← mul_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        mul_assoc 2, div_mul_cancel₀ _ p0.ne', Finset.prod_congr rfl fun o _ => div_mul_cancel₀ _ (z0 o).ne', Finset.prod_const, pow_add,
        mul_assoc, Finset.card_univ]
  · obtain ⟨⟨U, hU, u⟩, -⟩ := hGood.off T₁ t₁
    have cd := G.good.base.card U hU
    refine ⟨U, cd.trans_le (le_E_one_of_Le hR (.pow .discriminant_estimates_le_bound (.pairSub g1))), u, fun k A => ?_⟩
    obtain ⟨K, hK⟩ := exists_uniform_bound8 l hU k
    choose C C0 hC using fun x => (MixedShimura2.ProjectiveTransfer.hasThetaTransport_coord H a.b.hB1 G.good hGood x).rowSchedule
    obtain ⟨K', hKNonneg, hKBound⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x, C x * Real.exp (2 * Real.pi * (∑ i, ∑ j, |(MixedShimura2.ProjectiveTransfer.segmentProfile x.1 i j : ℝ)|) * A) ≤ K' :=
      have := fun x (_ : x ∈ Finset.univ) => mul_nonneg (C0 x) (Real.exp_pos (2 * Real.pi * (∑ i, ∑ j, |(MixedShimura2.ProjectiveTransfer.segmentProfile x.1 i j : ℝ)|) * A)).le
      ⟨_, Finset.sum_nonneg this, fun x => Finset.single_le_sum this (Finset.mem_univ x)⟩
    refine ⟨(K' ^ k) ^ 4 * K, fun T t b => le_trans ?_ (mul_le_mul_of_nonneg_left (hK _ t.2) (by positivity))⟩
    have : ‖co M T‖ ≤ K' * ‖thetaConstantAtLevel M (tau2 T)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => (hC x T t).trans (by
      rw [pow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (MixedShimura2.ProjectiveTransfer.norm_tailWitt_le _ _ b) (C0 x)).trans (hKBound x)) (norm_nonneg _))
    rw [← mul_assoc, ← mul_pow, mul_left_comm, ← mul_pow, cd]
    simp only [c0 T t]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) this _) (norm_nonneg _)) 4) (pow_pos (d0 T t) _).le

end ShimuraComponentBounds.IsProductDecomp
