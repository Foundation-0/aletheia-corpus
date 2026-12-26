/- Reading edition
Combines frame estimates and polynomial bounds for rational matrix spaces to obtain
arithmetic comparisons and a torsion compatibility statement with a congruence condition.
-/

import P.MixedShimura.A.ArithmeticBoundsForMixedLieData
import P.MixedShimura.P.PolynomialGrowthAndApproximationBounds
import P.Siegel.T.ThetaDualLatticeBound

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem frame_distance_estimate (f : Frame) : ThetaStandardAndRational := theta_standard_rational f.hOneLeL4 f.hSetup (dist2 f.hOneLeL4)
theorem frame_estimate_of_distance (f : Frame) : hOneLe11 := complex_rho_grade_one_blocks f.hSetup f.hLevel9 f.hRealize (frame_distance_estimate f) (ThetaMatrixArithmetic.ComponentCoverFromAction ThetaMatrixArithmetic.translation_rules_hold)
theorem frame_estimate_of_log_bound (f : Frame) : FactorNormBound := hGLe4 f.polyBounds f.hSBounds ThetaMatrixArithmetic.Z.hOneLeZ2
theorem frame_estimate_of_power_bounds (f : Frame) : PeriodMatrixStructure := T.hDoubleG f.hOneLeL4 f.estimates4 f.existsSubspace f.polyBounds f.hEnergy4 f.lift_spec4 f.hFrameSpec2
theorem matrix_space_polynomial_bounds : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties := ThetaMatrixArithmetic.Z.dvd_of_hat_eq_zero ThetaMatrixArithmetic.trace_duality_and_real_span ThetaMatrixArithmetic.Z.hOneLeZ2
theorem padic_valuation_comparison : ThetaMatrixArithmetic.EffectiveLieBound := ThetaMatrixArithmetic.hRelBound ThetaMatrixArithmetic.analytic_implicit_root_proof ThetaMatrixArithmetic.Z.hOneLeZ2 matrix_space_polynomial_bounds ThetaMatrixArithmetic.lieTrace_divisibility_bound ThetaMatrixArithmetic.e2 (ThetaMatrixArithmetic.e3 theta_dual_lattice_bound ThetaMatrixArithmetic.thetaTensorPowerProperties_holds) (ThetaMatrixArithmetic.hEstimate12 ThetaMatrixArithmetic.thetaTensorPowerProperties_holds ThetaMatrixArithmetic.trace_duality_and_real_span ThetaMatrixArithmetic.taggedIndexImage)

theorem small_mono4 {ι : Type} {U : Set (Matrix ι ι ℚ)} {X Y : ℝ} (h : ThetaMatrixArithmetic.Small2 U X) (le : X ≤ Y) : ThetaMatrixArithmetic.Small2 U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun i j => (h.2 i j).trans le⟩⟩)

theorem arithmetic_estimates_of_ext : BasePeriodBoundsFromExt := by
  intro ⟨f, _, _, _, _, _, _⟩ g c c0
  have hfBase := f.polyBounds
  have hfAux := f.lift_spec4
  have theta_standard_rational := frame_distance_estimate f
  have d0 := ThetaMatrixArithmetic.cast_finrank_pos
  have d3 := ThetaMatrixArithmetic.D.last_stage_size_bound
  have g2 := complex_rho_grade_two_blocks f.hOneLeL4 f.orbit_spec ThetaMatrixArithmetic.hAtZero3
  have hCombined := hComp10 hfAux f.hScaleBound20 theta_standard_rational
  have hDoubleG := frame_estimate_of_power_bounds f
  refine frobeniusData_mono (frobeniusData_and2 (f.hSetup g c c0) (frame_estimate_of_distance f g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, hCBound⟩ := hSizeBound9 f.reduction_exists2 (ThetaMatrixArithmetic.norm_lower_bound_of_conjugate_bounds ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g _ c 𝒯 B c0
  obtain ⟨κ, hGLe4⟩ := frame_estimate_of_log_bound f g c c0
  obtain ⟨a, hRelBound⟩ := padic_valuation_comparison (SymplecticIndex g)
  obtain ⟨c', c1, hcBound⟩ := f.reduction_exists2 g c c0
  obtain ⟨n, hn⟩ := exists_nat_ge (|C| + 1 / c')
  obtain ⟨e, he⟩ := IsPolynomiallyBounded.real_ceiling_bound (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by fun_prop)
  refine ⟨2 * e, ?_⟩
  intro τ k η hr hk hh
  have hTransBound := hCBound τ k η hr hk hh
  obtain ⟨hInitialCondition, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (hDoubleG g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (hfBase g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (theta_standard_rational g).2 τ hk.1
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
  obtain ⟨S, N, hN, bN⟩ := hRelBound _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (theta_standard_rational g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hTransBound i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((hfAux g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | hcLe2 τ ∈ project2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-hcLe2 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-hcLe2 τ) _ s s0).2.2 _ _ fun σ hσ N hN2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have hNDvdTwoMulSq : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (hCombined g σ τ u N mk hN2).1, fun ψ h i j => hNDvdTwoMulSq.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((hCombined g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => hNDvdTwoMulSq.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (pow_le_pow_mul6 (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have hCeilLe := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he hCeilLe
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have hCLe : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have hPowLe := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (SymplecticIndex g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2 by linarith) a
  have hPowMono := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans hPowLe) 2) κ
  replace hTransBound := fun i j => (hTransBound i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans hCLe)
  have hSumLe : imaginaryTrace τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |hcLe2 τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((hcBound τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (hTransBound (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have hBaseNonneg : 0 ≤ (x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a := by positivity
  have hPowNonneg : 0 ≤ ((x + (g + Fintype.card (SymplecticIndex g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [hTransBound i j], by linarith, small_mono4 S (by linarith), 𝔩, hl,
    small_mono4 ((hGLe4 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩

theorem hMulLog (base : ThetaBaseExistence) (a1 : NormalizedThetaGaloisExistence) (hMulLeftLe : GaloisCompositionAndLevelFourAction) (routing_lower_bound : GramDeterminantBounds) (d : ThetaStandardAndRational) (g : ℕ) : EventuallyOnPositiveMultiples fun M => ∀ (τ : CoordinateFamily g) k σ, Support2 M k τ →
    IsTrivialOn k σ → ∃ u, GaloisCompatibleData σ τ τ u ∧ CongruentMod (2 * M) (u (2 * M)) 1 := by
  have c2 := ThetaMatrixArithmetic.ComponentCoverFromAction ThetaMatrixArithmetic.translation_rules_hold
  refine frobeniusData_mono (frobeniusData_and2 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨baseData, 𝒯, B⟩, a1⟩ τ k σ hk hσ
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
  obtain ⟨T, hT, hTSpec⟩ := B.ratIndicator τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 hTSpec c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaConstantAtLevel M τ c₀ / σ (thetaConstantAtLevel M τ c₀), div_ne_zero (mul_ne_zero hKappaNe n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [valueRatio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hParity := (B.hLiftCongr γ hγ).imp (matrix_congr_of_dvd (baseData.mul_left 2)) (matrix_congr_of_dvd (baseData.mul_left 2))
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
