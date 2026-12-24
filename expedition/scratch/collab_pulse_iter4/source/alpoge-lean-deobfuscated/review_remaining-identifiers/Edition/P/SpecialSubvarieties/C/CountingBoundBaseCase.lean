/- Reading edition
Establishes an optimal point counting bound over rational coefficients from level, growth
and covering hypotheses, and combines many structural inputs into the base case and
squaring step.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.U.UniformBoundsFromCountingAndProjection
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U
open Siegel2 Matrix Complex MvPolynomial Polynomial5
variable {g M : ℕ}

theorem optimal_count_bound_rational (f : IsTrivialOn) {𝒯} {𝔉 : CoordinateFamily g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : GradingRep g M 𝒯) (hG : NormalizedThetaGaloisAtLevel g M)
    (hA : AnalyticUniformizationAtLevel g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (hFundamentalDomain : ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, 𝔉 (act2 γ.1 τ))
    (hCoordBound12 : ∀ τ, 𝔉 τ → IsReduced3 c τ) (hS : projectionEntryBound g c b) (hX : polyTorsionLevelBound g M b) (hC : countingYieldsCurve g M 𝔉 C)
    (hω : (slotDegree 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : OptimalCountBound rationalSet g M δ ω := by
  intro V hV
  have hMatrixHeight3 := f.bounded8 g M 𝒯 hl
  have hFAux := f.hSiegelLift g M 𝒯 hl hG
  have hGood18 : IsCutOutByHomogeneousEquations (siegelProof g) (thetaConstantAtLevel M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : negStep.HasBoundedFieldPresentation 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have hlFirst := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : seq2 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hlFirst.ne'
    rw [seq2, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ siegelProof g, F.BoundedAlgebraicDegree ⊥ d (thetaConstantAtLevel M p) → ∃ N ≤ b * d ^ b, HasSpecialLevel M (pointSpecialClosure M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.reduction_spec g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (LayeredIndex g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, hLeMul, hTripleDiffZero, u4, hComparison, hSix⟩ := HeightBounds13.exists_common_bound_sq_le_slot_degree hb hM hm
  have hBPos : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, hIterAckFour, hIterAckFive⟩ := HeightBounds13.exists_bounded_power_thresholds (C := (diagonal_equalizer_stable g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) hBPos one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((subgroup_index_le f.hSecondAux2 f.hLTwo hl).trans u1) hLeMul) (Nat.le_succ _)) hTripleDiffZero u4 hComparison
  have hO := counting_bound_of_uniformization (δ := δ + 1) (n := 8 * 1 * b) f hl hA hFundamentalDomain hCoordBound12 hS hBPos (by positivity) hC
  have hKey := negStep.optimal_family_card_le f hMatrixHeight3 hFAux hz hζ hK hGood18 hBPos hX' hO a3 a1 hIterAckFour
  rw [hcard] at hKey
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at hIterAckFive
  have hChain := (hIterAckFive.trans (HeightBounds13.pow_sixteen_mul_pow_five_le hSix (Nat.succ_pos _))).trans hω
  have hfin : {W | OptimalWithin2 M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hKey s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((hKey _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans hChain
  · obtain ⟨P, p1, p2, hStep16⟩ := (negStep.optimal_relations_and_special_bound f hMatrixHeight3 hFAux hz hζ hK hGood18 hBPos hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (hKey {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans hChain),
      p1, ⟨p2.1, fun _ => trivial⟩, hStep16⟩

theorem componentBounds_of_count (f : IsTrivialOn) {C : ℕ → ℕ} (hl : logT g M) (h : ∀ δ, OptimalCountBound Set.univ g M δ (C δ)) : HasComponentBounds g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ hGood18
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V hGood18
  have hMatrixHeight3 := f.bounded8 g M _ hl
  obtain ⟨-, -, hidx, -, hAuxProp, hinv, -, -⟩ := f.hSecondAux2 g M _ hl
  have hq := fun W' => FixedField.exists_optimal_lift_of_saturated (a := fun (γ : SubFamily g) τ => act2 γ.1 τ) (W' := W') (f.dimEq2 g M _ hl Γ hΓ) f.hNSucc
    (f.hFieldInput _ _ _ _ _ hMatrixHeight3).1
    (fun τ hτ => ⟨arithmetic_action_one3 f.hLTwo τ, fun γ _ => ⟨arithmeticAction_mem_of_terms f.hLTwo γ hτ, fun δ _ => arithmetic_action_mul3 f.hLTwo δ γ hτ⟩⟩)
    (fun W hW => ⟨translates_finite f.hLTwo hidx hinv Γ hW, fun γ _ => hAuxProp γ W hW⟩)
    (fun S hS γ _ => (f.reduction_spec g M _ hl).2.1 S hS γ) (special_iff_exists_level_special f.hLTwo hl hΓ)
    (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hMatrixHeight3 (f.hSiegelLift g M _ hl hG)).1 hV
  have hsub : {W | Optimal2 (forms2 Γ) Γ V W} ⊆ orbitSet Γ '' {W | OptimalWithin2 M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (CoordinateFamily g)), ∀ W, W ∈ s ↔ OptimalWithin2 M V W ∧ complexDimension2 M W = dim (forms2 Γ) W' :=
    ⟨hfin.toFinset.filter fun W => complexDimension2 M W = dim (forms2 Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, HasBoundedThetaRelations Set.univ M (dim (forms2 Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 hStep16 using fun W hW => hd' W hW j
  choose! k k1_2 k2 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (k1_2 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (hStep16 W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem base_case_and_squaring_holds (f : IsTrivialOn) (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T) (good : unipotentGrowth) (hProj8 : ExplicitProjectionEntryBound) (weight_bound_assembly : ThetaSystemFromGrowthBounds) (hThreeCircles : ThreeCirclesBound)
    (left_independent_input_proof : SmallPointGapAndCounting) (exists_scheme_bound_of_orthogonality : KernelAndDescentFromGrowthBounds) (eqn : ThetaRatioEquationsFromGrowthBounds) (ht : algebraicRelationHeightBound) (hcLe2 : torsionLevelFromDescentBounds) : BaseCaseAndSquaring := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => componentBounds_of_count f⟩
  have hGoodAtM := good g M hM hd
  generalize hb : E 20 M = b at hGoodAtM
  have hGoodComponent := hGoodAtM.hundred_le_lam
  obtain ⟨e1, e2⟩ := exists_scheme_bound_of_orthogonality g M b hGoodAtM
  have lv : uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hGoodAtM.dvd, ⟨_, hGoodAtM.grading_rep, hq g M hM⟩, hGoodAtM.is_galois_of_algebraic_alg_closed, _, e1⟩
  have h := ht g M _ lv ⟨hGoodAtM.mono (le_E 30 b), e1, (eqn g M b hGoodAtM lv).mono (up le_rfl)⟩
  rw [E_comp] at h
  have c := hcLe2 g M _ (hGoodComponent.E _) (le_E_of_le _ hGoodAtM.le_bound) hM (le_E_of_le _ hGoodAtM.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_comp] at c
  have lo := hGoodAtM.low.trans hGoodAtM.le.1
  have t := hThreeCircles g M _ (le_E_of_le _ lo) (weight_bound_assembly g M b hGoodAtM)
  rw [E_comp] at t
  have hNValuePos : (0 : ℝ) < N.reduce2 g := by exact_mod_cast N.siegelConstant_pos g
  have k : E 74 b ≤ ackermannBound2 M := by
    rw [← hb, E_comp]
    exact (iterate_le_ack_five (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨hGoodAtM.grading_rep, hGoodAtM.is_galois_of_algebraic_alg_closed⟩, (eqn g M b hGoodAtM lv).mono ((up le_rfl).trans k), optimal_count_bound_rational f hGoodAtM.grading_rep hGoodAtM.is_galois_of_algebraic_alg_closed hGoodAtM.as
    (le_trans (by norm_num) (hGoodComponent.E _)) (le_E_of_le _ hGoodAtM.le.1) (le_E_of_le _ hGoodAtM.le.2) hGoodAtM.red.1 hGoodAtM.red.2.1
    ((hProj8 g _ b hGoodComponent hGoodAtM.le_bound (one_div_pos.2 hNValuePos) (by rw [one_div, inv_inv]; exact_mod_cast hGoodAtM.red.2.2)).mono (real_le_E_of_le_E le_rfl))
    c (left_independent_input_proof g M _ hM (le_E_of_le _ lo) t) ?_⟩
  unfold SampleDomain
  generalize ackermannBound2 M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have hELe : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have hDeltaLe : δ ≤ δ + 1 + κ := by omega
  have hOneLe : 1 ≤ δ + 1 + κ := by omega
  exact tower_combined_bound_le _ ((hGoodComponent.E _).mono x1) x1 hELe hDeltaLe hOneLe

end GrowthBounds.U
