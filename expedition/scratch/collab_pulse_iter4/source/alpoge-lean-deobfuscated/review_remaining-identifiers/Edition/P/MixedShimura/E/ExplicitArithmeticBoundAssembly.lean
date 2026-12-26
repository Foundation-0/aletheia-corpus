/- Reading edition
Assembles theta lift, trace pairing and frame hypotheses into the main arithmetic
statements, including an explicit bound E4(R0) on the height multiplier for fields
generated after symplectic transformation.
-/

import P.SpecialSubvarieties.H.HeightBoundStatementCatalog
import P.Siegel.E.ExplicitTowerBoundDerivations
import P.MixedShimura.T.ThetaWeightParallelogram
import P.MixedShimura.N.NormalizerHeightBoundAssembly
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem theta_arith_of_trace_bound (hExplicitTower : GrowthBounds.TracePairingDivisibilityBound) : ThetaMatrixArithmetic.EffectiveLieCentralizerBounds :=
  have h := preliminary_hypotheses
  have c2 := h.hMulVec4 h.hA1
  ThetaMatrixArithmetic.effective_lie_centralizer_bounds h.auxIndex2 ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds small_lattice_bound_holds hExplicitTower (h.euclideanPlane h.tensorPower h.hR1) (ThetaMatrixArithmetic.effective_trace_dual_denominator_bound (ThetaMatrixArithmetic.bounded_pairing_denominator h.hA1 (h.auxChain h.hA1 (h.hGradient h.hA2)
    (h.annihilatorDescent h.hB1 h.hBLower2 h.wittPairRing h.substSystem) h.hOneLe2 c2 (h.recursiveBound2 h.auxIndex2 c2) h.hDPos3) (h.diagonalEstimates h.hA1 (h.derivationDescent2 h.transcDerivations)) (h.valuativeCert h.hA1)) h.tensorPower)
    (ThetaMatrixArithmetic.effective_subalgebra_projection_bound h.tensorPower h.hR1)
theorem statement_of_frame_trace (f : Frame) (hExplicitTower : GrowthBounds.TracePairingDivisibilityBound) : PeriodDataHeightBounds := by
  intro g M R₀ G
  have hfBase := f.polyBounds
  have hfAux := f.lift_spec4
  have hFApp := frame_distance_estimate f
  have d0 := ThetaMatrixArithmetic.cast_finrank_pos
  have d3 := ThetaMatrixArithmetic.D.last_stage_size_bound
  have g2 := complex_rho_grade_two_blocks f.hOneLeL4 f.orbit_spec ThetaMatrixArithmetic.hAtZero3
  have hComp10 := hComp10 hfAux f.hScaleBound20 hFApp
  have hFAux := frame_estimate_of_power_bounds f
  obtain ⟨hB₀, β⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hRedBound2, c0, hTheta10, B, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  have hM := G.grading_rep.1
  have g1 := exists_lift_congr_pm_one f.hRealize hFApp (ThetaMatrixArithmetic.ComponentCoverFromAction ThetaMatrixArithmetic.translation_rules_hold) hM G.grading_rep.2.1 B G.is_galois_of_algebraic_alg_closed
  have hGApp := siegel_entry_bound_holds g M R₀ G
  rw [← hRedBound2] at hGApp ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.grading_rep.2.1
  obtain ⟨κ, hKappaLe16, hKappaSpec⟩ := lie_size_exponent_bound hfBase (explicit_projection_entry_bound_proof f.hOneLeL4 hfBase) g c c0 R₀ hB₀ β hTheta10
  obtain ⟨a, hBoundLe7, hASpec⟩ := theta_arith_of_trace_bound hExplicitTower (SymplecticIndex g) _ (hB₀.E 1) (GrowthBounds.hMeetEstimate hB₀ β)
  rw [GrowthBounds.E_comp] at hBoundLe7
  obtain ⟨c', hCardBound19, c1, hCSpec⟩ := explicit_reduced_metric_bounds g c c0 R₀ hB₀ β hTheta10
  obtain ⟨C, hCEq⟩ : ∃ C : ℝ, C = GrowthBounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, hFinrankBound2, hn⟩ : ∃ n : ℕ, n ≤ GrowthBounds.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨GrowthBounds.E 4 R₀ + GrowthBounds.E 2 R₀,
    GrowthBounds.le_E_succ_of_Le (k := 4) hB₀ ((GrowthBounds.Le.pairSub le_rfl).add (GrowthBounds.Le.of_le_E_mono le_rfl (by decide))), by
      rw [hCEq, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl hCardBound19⟩
  rw [← hCEq] at hGApp
  obtain ⟨e, hcOneLe2, he⟩ := HasBoundedComplexity.real_ceiling_bound (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact MixedShimura2.HasBoundedComplexity.id2 | apply MixedShimura2.HasBoundedComplexity.const | apply MixedShimura2.HasBoundedComplexity.add | apply MixedShimura2.HasBoundedComplexity.mul | apply MixedShimura2.HasBoundedComplexity.pow) | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))
  refine ⟨2 * e, (GrowthBounds.le_E_succ_of_Le (k := 14) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), ?_⟩
  clear β hTheta10 hKappaLe16 hBoundLe7 hCardBound19 hFinrankBound2 hcOneLe2 hB₀ hCEq hRedBound2 G
  intro τ k η hr hk hh
  have hTransBound := hGApp τ k η hr hk hh
  obtain ⟨hInitialCondition, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (hFAux g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (hfBase g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (hFApp g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_ex_mul m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-hcLe2 τ) _ s s0).2.1 g (two_pow_d_le_D g τ hk.1)) hI hInitialCondition (fun c => by
    have : (s • ThetaAndLieBounds.realOrder τ) (ThetaMatrixArithmetic.cellsFromWires c) = s * thetaConstantAtLevel (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [thetaConstantAtLevel, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [ThetaMatrixArithmetic.cellsFromWires]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have hFinrankNonneg : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := hASpec _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (hFApp g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hTransBound i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((hfAux g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | hcLe2 τ ∈ project2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-hcLe2 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-hcLe2 τ) _ s s0).2.2 _ _ fun σ hσ N hPos13 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have hNDvdTwoMulSq : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (hComp10 g σ τ u N mk hPos13).1, fun ψ h i j => hNDvdTwoMulSq.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((hComp10 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => hNDvdTwoMulSq.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (pow_le_pow_mul6 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have hCeilLe := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he hCeilLe
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have b1 : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have b2 := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (SymplecticIndex g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2 by linarith) a
  have hPowLe55 := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans b2) 2) κ
  replace hTransBound := fun i j => (hTransBound i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans b1)
  have hSumLe45 : imaginaryTrace τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |hcLe2 τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((hCSpec τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (hTransBound (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have hBaseNonneg : 0 ≤ (x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a := by positivity
  have hPowNonneg : 0 ≤ ((x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [hTransBound i j], by linarith, small_mono4 S (by linarith), 𝔩, hl,
    small_mono4 ((hKappaSpec 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem exists_theta_lift_doubled (hMulLeftLe : GaloisCompositionAndLevelFourAction) (routing_lower_bound : GramDeterminantBounds) (d : ThetaStandardAndRational) {g M : ℕ} (hRelation3 : PointedDifferentialAlgebra.TaggedIndex g M) : ∀ (τ : CoordinateFamily g) k σ, Support2 M k τ →
    IsTrivialOn k σ → ∃ u, GaloisCompatibleData σ τ τ u ∧ CongruentMod (2 * M) (u (2 * M)) 1 := by
  have c2 := ThetaMatrixArithmetic.ComponentCoverFromAction ThetaMatrixArithmetic.translation_rules_hold
  obtain ⟨_, 𝒯, ⟨hM, hPullData, -⟩, -, B, -, a1⟩ := hRelation3
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot_ex_inv (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem_subfield hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_int_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : Siegel2.CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, hKappaNe, h⟩ := mk.val
  replace h : ∀ c, σ (thetaConstantAtLevel M τ c) = κ * thetaConstantAtLevel M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [shift_survives_zero_eq_self] at p
    rw [theta_level_eq_shifted d hk.1, theta_level_eq_shifted d mk.tgt, ← theta_rational_eq_shifted d hk.1, h M _ (by positivity) dvd_rfl, theta_rational_eq_shifted d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaMatrixArithmetic.reduce2, ThetaMatrixArithmetic.reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, hTSpec2⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 hTSpec2 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaNe n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (hPullData.mul_left 2)) (matrix_congr_of_dvd (hPullData.mul_left 2))
  have hDvd : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (congr_iff_reduce_eq.1 (mk.action_entry_compatible _ _ (by positivity) hDvd)).trans (congr_iff_reduce_eq.1 (matrix_congr_of_dvd hDvd u1))
  have mk' := (hMulLeftLe g).1 σ _ _ _ _ _ _ mk ((hMulLeftLe g).2 γ τ' mk.tgt hParity)
  obtain h | h := B.hLiftCongr γ hγ
  · exact ⟨_, mk', by simpa only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one] using h⟩
  · have := (hMulLeftLe g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(routing_lower_bound g).1 (-1), show intToRat (-1 : MatrixFamily g ℤ) = -1 from (ThetaMatrixArithmetic.intMatrixToRat_neg 1).trans (congrArg _ ThetaMatrixArithmetic.intMatrixToRat_one),
      ((routing_lower_bound g).2.2.1 _).2] at this
    exact ⟨_, (hMulLeftLe g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [congr_iff_reduce_eq, map_mul, u4, map_one, mul_one, congr_iff_reduce_eq.1 h, map_neg, neg_mul_neg]⟩
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem ext_implies_lift_statement : Ext → AlgebraicityFieldExtension := by
  intro ⟨f, _, _, zero_add_shift_eq_mixed_add_zero, _, b, is_galois_of_algebraic_alg_closed⟩ g M hRelation3 hGBound15 R₀ hB₀ β β'
  have d := frame_distance_estimate f
  have g1 := exists_theta_lift_doubled f.hRealize f.hL2 d hRelation3
  have g2 := exists_theta_lift_doubled f.hRealize f.hL2 d hGBound15
  obtain ⟨_, _, ⟨hM, hPullData, -⟩, -, -, -, -⟩ := hRelation3
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := hGBound15
  obtain ⟨C, hKappaLe16, hCBound⟩ := T.field_degree_orbit_bound_proof f.hL2 d (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at hKappaLe16
  refine ⟨8 * (M ^ 2) ^ 2 * C, (GrowthBounds.le_E_succ_of_Le (k := 2) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun τ k hk => ?_⟩
  clear β β' hKappaLe16 hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := exists_field_with_root_of_unity k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := hCBound τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (rationalSymplecticAction · τ) ThetaMatrixArithmetic.intMatrixToRat_one).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le hWitness σ hσ N hPos13 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (zero_add_shift_eq_mixed_add_zero.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, hTFirst, hTSpec, -⟩ := is_galois_of_algebraic_alg_closed.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N hPos13 n => galois_transport_shifted_theta b.2.1 mk (N := N) hPos13 n
  simp only [e1, e2, hTFirst, hTSpec] at H
  obtain ⟨hBSpec, hBAux, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ hPullData) τ hk.1
  have : ∀ j, ∃ l : SymplecticIndex g → ℤ, (lowerUnit T')ᵀ j = vᵀ j + augmentedCoords l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, v *ᵥ augmentedCoords (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, augmentedCoords, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (eval2 M τ (vᵀ j) a) = s * eval2 M τ ((lowerUnit T')ᵀ j + augmentedCoords c) a := fun a => by
      obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 u1
      rw [genericFiber_eq_valClosure, genericFiber_eq_valClosure, valClosure, valClosure, h, shift_congr_mod ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaMatrixArithmetic.reduce2, ThetaMatrixArithmetic.reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (hBSpec (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := hBAux ((lowerUnit T')ᵀ j + augmentedCoords c) (vᵀ j) ⟨s * eval2 M τ (vᵀ j) a / σ (eval2 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (hWitness j i a)
        rw [← genericFiber_eq_valClosure, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [augmentedCoords]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N hPos13 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [MixedShimura2.hIdem4, ThetaMatrixArithmetic.hIdem4, ofReal_div, ofReal_ofNat] using (hComp10 f.lift_spec4 f.hScaleBound20 d g σ τ u₀ N mk₀ hPos13).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, augmentedCoords, show ∀ j, lowerUnit T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility GlobalSections2)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem assemble_final_from_parts : Ext → GlobalSections2 → HeightAxioms → Special2.ThetaHeightQuadraticStatement → ThetaSymmetry → PenalizedGeneratorBounds → MixedArithmeticStatement → ThetaFieldDegreeBound → ThetaTranslationBoundStatement → PeriodDataHeightBounds → AlgebraicityFieldExtension → BoundedRationalTranslationDecomposition → BlockRelationDataBounds := by
  intro ⟨f, hMulFactLe, _, zero_add_shift_eq_mixed_add_zero, _, b, _⟩ h0 h1 n1 hN1Aux matrixBlock pt dg progression2 hBeta20 gp c1 g M b₀ ⟨G, lo, hRelation3, hGBound15⟩ r R₀ hR0Aux β'
  have hB₀ := (GrowthBounds.large_base_and_genus_le_of_growth G).1.mono hR0Aux
  have hGLe6 := (GrowthBounds.large_base_and_genus_le_of_growth G).2.trans hR0Aux
  have hLeBeta := G.le.1.trans hR0Aux
  obtain ⟨M0, hPullData, -⟩ := G.grading_rep
  obtain ⟨e₁, hKappaLe16, hBeta20⟩ := hBeta20 g M b₀ G
  replace hKappaLe16 := hKappaLe16.trans (GrowthBounds.E_mono 15 hR0Aux)
  obtain ⟨C, hBoundLe7, gp⟩ := gp g M hRelation3 hGBound15 R₀ hB₀ hGLe6 hLeBeta
  obtain ⟨C₀, C0, hC0LeR0, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : CoordinateFamily g, IsReduced3 (1 / N.reduce2 g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + imaginaryTrace τ))) ≤ ‖eval2 M τ y‖ ∧ ‖eval2 M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 hR0Aux, lo⟩
  generalize (1 / N.reduce2 g : ℝ) = c at hBeta20 lo ⊢
  obtain ⟨m, e₂, hCardBound19, hFinrankBound2, matrixBlock⟩ := matrixBlock (SymplecticIndex g) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  obtain ⟨e₃, hcOneLe2, dg⟩ := dg (SymplecticIndex g) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at hCardBound19 hFinrankBound2 hcOneLe2
  obtain ⟨e₄, hExponentBound5, progression2⟩ := progression2 (SymplecticIndex g) M (m * r) hPullData M0 _ (hB₀.E 4) (GrowthBounds.le_E_succ_of_Le (k := 3) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_of_le _ hLeBeta) (GrowthBounds.le_E_succ_of_Le (k := 3) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  obtain ⟨e₅, hE5Spec, c1⟩ := c1 g r m _ (hB₀.E 3) (GrowthBounds.le_E_of_le _ hGLe6) (GrowthBounds.le_E_of_le _ β') hCardBound19
  obtain ⟨c₁, hC1Spec, n1⟩ := n1 (SymplecticIndex g) M hPullData M0 _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))) (GrowthBounds.le_E_of_le _ hLeBeta)
  rw [GrowthBounds.E_comp] at hExponentBound5 hE5Spec hC1Spec
  obtain ⟨A₀, hA0Le, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ GrowthBounds.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (GrowthBounds.real_le_E_of_le_base 2 hC0LeR0) hC1Spec⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, hDataZ⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (SymplecticIndex g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, hExpPos3, he⟩ := HasBoundedComplexity.outputMatrix (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst hDataZ hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact MixedShimura2.HasBoundedComplexity.id2 | apply MixedShimura2.HasBoundedComplexity.const | apply MixedShimura2.HasBoundedComplexity.add | apply MixedShimura2.HasBoundedComplexity.mul | apply MixedShimura2.HasBoundedComplexity.pow) | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))
  refine ⟨e, hExpPos3, fun T k X ⟨hT, hr, hWitness, _⟩ ⟨_, hTRank, hDegBound26, rk, dX, hX⟩ => ?_⟩
  clear β' hGLe6 hLeBeta hC0LeR0 hExpPos3 hKappaLe16 hBoundLe7 hCardBound19 hFinrankBound2 hcOneLe2 hExponentBound5 hE5Spec hC1Spec hA0Le hB₀ hRelation3 hGBound15 G hR0Aux
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace hDataZ := congrFun hDataZ X
  replace he := he X
  beta_reduce at hp hδ hβ hDataZ he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have rho_inv_mul_rho : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ hPullData
  have d := frame_distance_estimate f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N hPos13 neg_one_zpow_mul_self3 y => genericFiber_eq_valClosure N _ y ▸ (b.1 g N hPos13 neg_one_zpow_mul_self3 _ hr.1).1 y
  simp only [genericFiber_eq_valClosure] at co
  have z0 : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, v *ᵥ augmentedCoords 0 = 0 := fun v => by simp [show augmentedCoords (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have hMulVecSingle : ∀ (v : MixedShimura2.IsPowerProductForm g r ℝ) j, v *ᵥ augmentedCoords (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, augmentedCoords, Pi.single_apply]
  have nu : thetaConstantAtLevel M (tau2 T) = valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder (tau2 T)) M 0 := funext fun a => by
    rw [theta_level_eq_shifted (frame_distance_estimate f) hr.1]
    simp [valClosure, twistedTranslate, logDeriv2, expTwoPiI_zero]
  have s0 := subvector_height_bound h0 h1 rk (ne M M0 rho_inv_mul_rho 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have hDiagCoeff := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [mulVec_diagonal_basis_eq_row] at hDiagCoeff
  have s1 := fun j => subvector_height_bound h0 h1 rk (ne M M0 rho_inv_mul_rho ((lowerUnit T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (GaloisActionOnDomainPoints.ex_ne_zero _) (hDiagCoeff j)
  clear co hDiagCoeff b zero_add_shift_eq_mixed_add_zero hT rk
  generalize tau2 T = τ at *
  generalize lowerUnit T = v at *
  have hk : Support2 M k τ := ⟨hr.1, hTRank, hDegBound26, fun a b => by rw [valueRatio, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨b1, b2, hPowLe55, 𝔩, hl, hSumLe45⟩ := hBeta20 τ k _ hr hk (integral_size_of_height h0 hMulFactLe hk (nu ▸ ne M M0 rho_inv_mul_rho 0) dX (nu ▸ s0.2.1.trans hX))
  clear hBeta20
  have hFinrankPowLeP : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := matrixBlock _ _ p T'.right_base_of_compatible_forms d.1 (Nat.cast_nonneg _) (small_mono4 hPowLe55 hFinrankPowLeP)
  clear matrixBlock
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have hDLeDelta : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : arithmeticSubgroup (ThetaAndLieBounds.realOrder τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [ThetaMatrixArithmetic.cellsFromWires, survives]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (hN1Aux.2 g τ hr.1) (a1 l).1 M0 rho_inv_mul_rho
  have hPos13 : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, routing_lower_bound, d2, r2⟩ := exists_common_field_extension4 k₁ (b := β) (P := fun (i : Fin (m * r)) K => firstRadius K (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (intToRat (upperRightBlock (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (hPos13 i.divNat)
    obtain ⟨K₁, _, u1, hUpper33, hKOneSpec⟩ := exists_field_with_root_of_unity k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := hPos13 i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, hKOneLeKTwo, hKTwoDegreeBound, y2⟩ := dg _ _ _ K₁ _ _ T' (hPos13 _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, hKTwoLeKThree, hKThreeDegreeBound, hBound38⟩ := dg _ _ _ K₂ _ _ T' (hPos13 _) fun σ hσ => G K₂ (u1.trans hKOneLeKTwo) σ hσ 0
    rw [hMulVecSingle] at y2
    rw [z0] at hBound38
    refine ⟨K₃, inferInstance, hKThreeDegreeBound.trans ((Nat.mul_le_mul_right _ (hKTwoDegreeBound.trans (Nat.mul_le_mul_right _ hKOneSpec))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (hKTwoLeKThree (hKOneLeKTwo hUpper33)) (fun a b => hKTwoLeKThree (y2 a b)) hBound38 a b)⟩
    have := hDLeDelta i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, neg_one_zpow_mul_self3, -, hFamilySpec⟩ := n1 _ _ _ g T' (ThetaAndLieBounds.two_pow_d_le_D g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ projectiveHeight (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (projectiveHeight (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have hCastLeZ : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := progression2 _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (intToRat (upperRightBlock (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (ThetaAndLieBounds.two_pow_d_le_D g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => hCastLeZ p (by omega) ((abs_neg _).trans_le ((b1 i j).trans hFinrankPowLeP))) s0.1 (hCastLeZ X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have cartanForm_map_one := (hFamilySpec _ ((neg_one_zpow_mul_self3 _).2 (s1 i.modNat).1)).1 _ (hPos13 i.divNat) (dvd_mul_left _ _)
      have hZeroDivisor := (hFamilySpec _ ((neg_one_zpow_mul_self3 _).2 s0.1)).1 _ (hPos13 i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 cartanForm_map_one.1 hZeroDivisor.1).imp_right fun h => hCastLeZ (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (SymplecticIndex g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (SymplecticIndex g))
      push_cast
      linarith [cartanForm_map_one.2, hZeroDivisor.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (exists_translate_norm_lower_bound M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (hCastLeZ (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (b2.trans hFinrankPowLeP) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ routing_lower_bound r2)
  obtain ⟨q, v₀, U, q0, hUpper33, y2, hBound38, hUSpec⟩ := c1 τ hr.1 v (fun l => upperRightBlock (A l)) D ((Z + 2) ^ e₄ + δ) hWitness (fun l => ⟨(a1 l).1.1,
    (hDLeDelta l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have hPLePow : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, small_mono4 hSumLe45 (hFinrankPowLeP.trans hPLePow), small_mono4 hPowLe55 (hFinrankPowLeP.trans hPLePow), q0, hUpper33.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), row_spans_mono hBound38 he, hUSpec⟩
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (beta2 depth4 projectiveHeight coordinateRatio ht specializationData4 GlobalSections2)
open ThetaMatrixArithmetic (IntLatticeEnd queryKey)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem explicit_arith_data_bound (x : Ext) (h0 : GlobalSections2) (h1 : HeightAxioms) (hq : PointedDifferentialAlgebra.SymplecticActionHeightBound) {M R₀ : ℕ} (hRelation3 : PointedDifferentialAlgebra.TaggedIndex g M) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (hLeBeta : M ≤ R₀) : ∃ a : ℕ, a ≤ GrowthBounds.E 4 R₀ ∧ ∀ (T : CoordinateFamily (g + r)) (k : Special2.ComplexSubfield) [NumberField k]
    y (γ : SubFamily (g + r)) (X : ℕ), specializationData4 M T k y → FixesLowVectors γ → act2 γ.1 T ∈ siegelBlockMatrices g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', HasBoundedArithmeticData M (act2 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, hKappaLe16, hq⟩ := hq g M hRelation3 r R₀ hB₀ β β' hLeBeta
  obtain ⟨_, _, hRelation3⟩ := hRelation3
  have off := (x.b.2.2.2.2.1 g r M _ _ hRelation3).off
  refine ⟨(Fintype.card (PreservesUpper g r M) + 1) * 3 ^ c, (GrowthBounds.le_E_succ_of_Le (k := 3) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun T k _ y γ X ⟨hT, hDegBound26, hy⟩ hγ hT' hX => ?_⟩
  clear β β' hLeBeta hKappaLe16 hB₀
  have ne : ∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : firstRadius k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, hDegBound26, rk⟩ ((x.zero_add_shift_eq_mixed_add_zero.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have hyPos := (proj_height_products_le h0 (ne T hT) hy).1
  have b1 := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : Special2.HasBoundedAnnihilatingPolynomial (co M (act2 γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ projectiveHeight (co M (act2 γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have b2 := (I.products_height_le_card_mul h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (PreservesUpper g r M))
  refine ⟨hyPos, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem assemble_top_statement : Ext → GlobalSections2 → HeightAxioms → PointedDifferentialAlgebra.SymplecticActionHeightBound → ExpTranslationBoundStatement → TraceExponentialHeightBound → BoundedTraceAnnihilatorDecomposition → RelationSpaceConjugacy → SplitNormalizerDescription → LieAlgebraGeneratorBounds → BlockRelationDataBounds → SpecialPointTorsionOrderBound := by
  intro x h0 h1 hq hE4_2 beta c2 hConstA hConstB hE5_2 hBound59 g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, rho_inv_mul_rho, hMCondition, -, hAuxBound, hKeyAux, -⟩ := x.zero_add_shift_eq_mixed_add_zero
  obtain ⟨e₁, hKappaLe16, hBound59⟩ := hBound59 g M b₀ lx r R₀ β β'
  obtain ⟨G, -, hRelation3, -⟩ := lx
  have hB₀ := (GrowthBounds.large_base_and_genus_le_of_growth G).1.mono β
  have hGLe6 := (GrowthBounds.large_base_and_genus_le_of_growth G).2.trans β
  have hLeBeta := G.le.1.trans β
  obtain ⟨c, -, -, hRedBound2, -, -, -, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  rw [← hRedBound2] at hBound59
  obtain ⟨a, hExpPos3, pr⟩ := explicit_arith_data_bound x h0 h1 hq hRelation3 hB₀ hGLe6 β' hLeBeta
  obtain ⟨e₂, hBoundLe7, c2⟩ := c2 g r R₀ hB₀ hGLe6 β'
  obtain ⟨e₃, hCardBound19, beta⟩ := beta g M hRelation3 r R₀ hB₀ hGLe6 β' hLeBeta
  obtain ⟨e₄, hFinrankBound2, hE4_2⟩ := hE4_2 (r * r) _ (hB₀.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  rw [GrowthBounds.E_comp] at hFinrankBound2
  obtain ⟨e₅, hcOneLe2, hE5_2⟩ := hE5_2 g r R₀ hB₀ hGLe6 β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, hDataZ⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (SymplecticIndex g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, hExponentBound5, he⟩ := HasBoundedComplexity.real_ceiling_bound (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW hDataZ hY hp; beta_reduce; repeat' first | (with_reducible first | exact MixedShimura2.HasBoundedComplexity.id2 | apply MixedShimura2.HasBoundedComplexity.const | apply MixedShimura2.HasBoundedComplexity.add | apply MixedShimura2.HasBoundedComplexity.mul | apply MixedShimura2.HasBoundedComplexity.pow) | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))
  refine ⟨e, hExponentBound5, fun T k _ y hy => ?_⟩
  clear β β' hGLe6 hLeBeta hExpPos3 hKappaLe16 hBoundLe7 hCardBound19 hFinrankBound2 hcOneLe2 hExponentBound5 hB₀ hRedBound2 G
  obtain ⟨γ, hγ, hr⟩ := (hMCondition g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨hyPos, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, size_at_most_of_transformed x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr hyPos hRelation3 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize act2 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace hDataZ := congrFun hDataZ X
  replace hW := congrFun hW X
  beta_reduce at hp hY hDataZ hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, b1, b2, hPowLe55, mU⟩ := hBound59 T' k' X hr hk
  clear hBound59
  rw [← hp] at b1 hPowLe55
  replace b2 : ∀ i j, |v₀ i j| ≤ p := fun i j => (b2 i j).trans_eq (by exact_mod_cast hp.symm)
  have hXPowLeSum : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p hPowLe55
  obtain ⟨n, n0, hNBound, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (row_spans_mono hPowLe55 (by omega))
    (branch_mul_mem_realSpan f.existsSubspace hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, hKBound, hK⟩ := exists_common_field_extension4 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * shiftedCentralBlock T' (hqFixed q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := hE4_2 K Z _ (Nat.cast_le.2 (hKBound.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta hE4_2 hK hKBound
  obtain ⟨q', s₀, L, cartanForm_map_one, d1, d2, d3, hLProperty⟩ := c2 (shiftedCentralBlock T' (hqFixed q v₀)) W n n0 (by omega) (((hMCondition g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (shifted_block_re_bound hr q0 b2 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := hConstB g r _ 𝔩 U L hl ⟨((f.existsSubspace g).2.2.2.2 _ hr.2.1.1).1.2.1, hLProperty.2.1, mU.1, hLProperty.2.2.1⟩
  obtain ⟨𝔢, hSubmoduleCarrierEq⟩ : ∃ 𝔢 : Submodule ℚ (MatrixFamily g ℚ), (𝔢 : Set (MatrixFamily g ℚ)) = IntLatticeEnd (-hcLe2 (tau2 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (intStep (Siegel2.partner (tau2 T')))), Set.ext fun a => (mem_commutant_iff_commute f hr.2.1.1 a).symm⟩
  rw [← hSubmoduleCarrierEq] at A2 s2
  refine hE5_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (row_spans_of_small s1' hXPowLeSum) (row_spans_of_small s2 hXPowLeSum) (row_spans_mono hPowLe55 (by omega))
    (row_spans_mono d3 (by omega)) q0 (by omega) cartanForm_map_one (by omega) (fun i j => (b2 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [hqFixed, cartanForm_map_one.ne'] using hLProperty.1.apply i j
  · rw [beta2, span_bot_eq_partner m1]
    exact (duplication_normalizer_inf hAuxBound hKeyAux (lift_isLowFixingSymplectic rho_inv_mul_rho _ hLProperty.1) (hConstA g r T' hr.1 _ U _ L mU hLProperty) A).trans (A2 _)
end MixedShimura2.MixedArithmeticBounds
end
