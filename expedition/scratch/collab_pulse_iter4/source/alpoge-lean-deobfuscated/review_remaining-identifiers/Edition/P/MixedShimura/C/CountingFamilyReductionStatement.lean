/- Reading edition
States that the point-counting statement follows from packaged orbit, function-field,
analytic toolkit and theta inputs together with curve atypicality and a growth statement,
through a reduction to counting families.
-/

import P.MixedShimura.B.BlockSumCurvesAndTranscendenceBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem counting_family_reduction (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (ju : CurveAtypicalityStatement) (aevalTower_aeval_scaled : GrowthStatement) : PointCountingStatement := fun g =>
    EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (b.frobStep g)) (ju g)) (aevalTower_aeval_scaled g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, aevalTower_aeval_scaled⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have hAuxBound := b.hMLeB2 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.frobBase g₁).choose_spec.2 _ (b.frobBase g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := hAuxBound.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.degBound3 g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, hBaseBound⟩ := exists_bounded_lie_for_blockSum_translates G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : CoordinateFamily (g₁ + g + (r₁ + r))), exists_lift_embedding U T < B ∧ periodGraphPairRank U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have hFixesLowVectors : ∀ γ : Γ.filter FixesLowVectors, FixesLowVectors γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z hDataZ using fun (γ : Γ.filter FixesLowVectors) (Z : 𝒮) => exists_model_stable_under_translate G l hAuxBound Z.1 (hFixesLowVectors γ)
  choose C hC using fun x : (Γ.filter FixesLowVectors × 𝒮) × Fin B × Fin B => exists_trdeg_bound_for_curves G l k b M0 hg (ha r 𝔲 D)
    (closed_image_of_fixesLow G b hg D (hFixesLowVectors x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S hNPos h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.hSymmetricInput g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => integralChange_mono_const c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, hSubsetSpec⟩ := exists_subset_card_gt_of_cover C (fun x p => ∃ q ∈ siegelBlockMatrices g r, NonzeroScalarProportional (D.θ p) (D.θ q) ∧ act2 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).CoordPolynomial ∧
      IsReducedMixedPoint (min c c₁) (act2 x.1.1.1.1 q) ∧ act2 x.1.1.1.1 q ∈ act2 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.complexDimension2 (D.toFamily2 (act2 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) ∧ SizeAtMost2 𝔥 ((1 + N₀) * N) ∧
        exists_lift_embedding (degreeBlock 𝔥) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) = x.2.1 ∧ periodGraphPairRank (degreeBlock 𝔥) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (act2 γ₁.1 s) T) → T ∈ D.toFamily2 (act2 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, hPointConstraint, hPointSpec⟩ := h1 p hp
    have m := subset_of_closed6 hV a1
    obtain ⟨Y, hYMem, hYPRel⟩ := s1 p m
    obtain ⟨hPointMem, -, -, _, -, hYSpec⟩ := s2 Y p hYPRel
    obtain ⟨-, n1, -, hPointSpec2⟩ := ((l.hMatrixInput g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, hQMemOrbit, hQMemYZ⟩ : ∃ q ∈ lieLocus (modular_uniform_below_budget g 𝔲) p, q ∈ Y.Z :=
      ⟨_, hPointSpec2.ge ⟨_, (hYSpec.self_of_nhdsWithin m).1, rfl⟩, (hYSpec.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.hSymmetricInput g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => integralChange_mono_const c0 (min_le_left _ _)) q hQMemOrbit.1
    obtain ⟨γ', hGammaPrimeMem, hGammaPrimeFilter, hGammaPrimeRel⟩ := (hΓ γ g1).2
    have hActionMem := arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hGammaPrimeRel) hQMemOrbit.1
    have hActionComp : act2 γ'.1 (act2 (γ'⁻¹ * γ).1 q) = act2 γ.1 q := by
      rw [← arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l hGammaPrimeRel) hGammaPrimeFilter hQMemOrbit.1, mul_inv_cancel_left]
    have hSeparation := (D.sep p m _ hActionMem).2 ⟨_, hGammaPrimeRel, q, hQMemOrbit, rfl⟩
    have hPointImage := hDataZ ⟨γ', Finset.mem_filter.2 ⟨hGammaPrimeMem, hGammaPrimeFilter⟩⟩ ⟨Y, hYMem⟩ _ hGammaPrimeRel q ⟨hPointMem hQMemOrbit, hQMemYZ⟩
    rw [mul_inv_cancel_left] at hPointImage
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.toFamily2 (act2 γ.1 q) = act2 γ.1 '' D.toFamily2 p := by
      rw [((aevalTower_aeval_scaled r 𝔲 D V hV q hQMemOrbit.1).2 γ g1).2.1, ((aevalTower_aeval_scaled r 𝔲 D V hV p m).1 q hQMemOrbit.1 ((D.sep p m q hQMemOrbit.1).2 (mem_orbit_hull _ hQMemOrbit))).1]
    obtain ⟨auxData, d1, d2⟩ := hBaseBound 𝔥 _ N a3 hPointConstraint
    obtain ⟨δ, d3, -, hDeltaSpec⟩ := (l.orbitEquiv g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨hDeltaLeft, hDeltaRight⟩ := exists_conjugate_lie2 G δ auxData
    have hPointConsequence := (d2 s hs' q hQMemOrbit.1).2 ⟨p, ((l.hPartitionInput g r _ p n1).2.1 q hQMemOrbit).2.1.ge (mem_own_lie_domain _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨hGammaPrimeMem, hGammaPrimeFilter⟩⟩, ⟨Y, hYMem⟩), ⟨_, (hB (degreeBlock hDeltaLeft) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 q))).1⟩,
      ⟨_, (hB (degreeBlock hDeltaLeft) (reindexedBlockDiagonal (act2 γ₁.1 s) (act2 γ.1 q))).2⟩), _, hActionMem, hSeparation, ?_⟩
    rw [hActionComp, e1]
    refine ⟨hPointImage.1, g2, ⟨⟨_, mem_closed_of_proportional hV a1 hActionMem hSeparation, hActionComp⟩, hPointImage.2⟩, (closed_image_of_fixesLow G b hg D g1 cl).2.2.trans a2, hDeltaLeft,
      hDeltaSpec s hs' q hQMemOrbit.1 ▸ ((eq_zero_of_posDef_adjoint_trace G l d3 hDeltaRight).2.2 _ hPointConsequence.1).2.1 hPointConsequence, budget_mono2 ((eq_zero_of_posDef_adjoint_trace G l d3 hDeltaRight).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := arithmeticAction_mem_of_terms G l (fixes_low_inv l g1) hT
    have f2 := arithmetic_action_inv_apply2 G l (fixes_low_inv l g1) hT
    rw [inv_inv] at f2
    have hDeltaCond := ((eq_zero_of_posDef_adjoint_trace G l (fixes_low_inv l d3) (lie_conjugacy_inv δ hDeltaRight)).2.2 _ h.1).2.1 h
    rw [← f2, ← hDeltaSpec s hs' _ f1, arithmetic_action_inv_apply2 G l d3 (((l.orbitEquiv g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at hDeltaCond
    obtain ⟨T', hTPrimeCond, hTSpec⟩ := (d2 s hs' _ f1).1 hDeltaCond
    exact ⟨_, mem_closed_of_proportional cl (hPointSpec T' hTPrimeCond.1 hTSpec) f1 (projectively_equivalent_symm ((D.sep _ f1 _ hTPrimeCond.1).2 (mem_orbit_hull _ hTPrimeCond))), f2⟩) h3
  choose! q hQMemOrbit hQMemYZ theta_structure_properties fourCoordinateTensor using t2
  obtain ⟨T, u1, hTBound, hTCond, u4, hTSpec2⟩ := hC x _ r2 n _ (S'.image fun p => act2 x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) hNPos)
    (Finset.forall_mem_image.2 fourCoordinateTensor) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := hQMemYZ p hp
        obtain ⟨a', a2, a3⟩ := projectively_equivalent_symm (hQMemYZ p' hp')
        rw [← arithmetic_action_inv_apply2 G l (hFixesLowVectors x.1.1) (hQMemOrbit p' hp'), ← show _ = act2 _ (q p') from e, arithmetic_action_inv_apply2 G l (hFixesLowVectors x.1.1) (hQMemOrbit p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((aevalTower_aeval_scaled r 𝔲 D V hV p (subset_of_closed6 hV (h1 p (t1 hp)).1)).1 _ (hQMemOrbit p hp) (hQMemYZ p hp)).2 (((aevalTower_aeval_scaled r 𝔲 D V hV _ (hQMemOrbit p hp)).2
    _ (hFixesLowVectors x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closed_image_of_fixesLow G b hg D (hFixesLowVectors x.1.1) hV).1 hTBound (e ▸ theta_structure_properties p hp) hTCond u4 hTSpec2))⟩
end MixedShimura2
