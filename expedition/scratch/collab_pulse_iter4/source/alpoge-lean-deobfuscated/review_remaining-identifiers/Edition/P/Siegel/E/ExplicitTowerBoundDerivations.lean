/- Reading edition
Combines frame hypotheses and preliminary inputs to derive explicit tower-indexed bounds,
giving exponents controlled by iterated functions E 15 and E 16 of the base parameter.
-/

import P.Siegel.L.LieSizeAndEntryBounds
import P.Siegel.C.CommutantAndKernelBounds
import P.AdditionalResults.E.EffectiveMatrixBoundAssembly
import P.AdditionalResults.E.EffectiveDualPairingDenominator
import P.Siegel.E.ExplicitProjectionEntryBounds
import P.Siegel.T.ThetaDualLatticeBound

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem assemble_relation_input_bundle (hDoubleG : PeriodMatrixStructure) (dyadic_theta_dependence2 : ValuationBoundStatement) : GrowthBounds.torsionLevelFromDescentBounds := by
  intro g M R₀ hR hκ hM hMProp hNext lt ht
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ GrowthBounds.slotDegree (99 * r) R₀ ∧ ∀ (τ : CoordinateFamily g) k, Support2 M k τ → Module.finrank ℚ (partner τ) < r →
      ∃ N, KernelTestBounds τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, hA3⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := le_pow_of_le_log_pow a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, GrowthBounds.tower_block_succ_bound hR (by
        rw [hA3]; have := GrowthBounds.exponent_le_slotDegree (99 * r) R₀; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), fun τ k hk hr => ?_⟩
      clear β
      have e := (hDoubleG g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, hNormLeR, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := hNext τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((hDoubleG g τ hk.1).2.2.2.2 𝔫 hNormLeR nm nn) nm n0 nd
        obtain ⟨N₁, c1, b1⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1).trans
          (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (MatrixFamily g ℚ) + 1)
  replace β := β.trans (GrowthBounds.tower_le_E_two (GrowthBounds.le_E_one_of_Le hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
  have β' : (8 * M ^ 2 + 2) ^ b ≤ GrowthBounds.E 3 R₀ := GrowthBounds.le_E_succ_of_Le (k := 2) hR (by have := GrowthBounds.le_E_of_le 2 hMProp; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, hKSpec⟩ := dyadic_theta_dependence2.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (partner τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (hDoubleG g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (GrowthBounds.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem explicit_bound_level_fifteen (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (minLie : MinimalLieDomainProperties) (theta_standard_rational : ThetaStandardAndRational) (d2 : ThetaSymplecticStatement) (d0 : ThetaMatrixArithmetic.ThetaScalingInvariance) (d3 : ThetaMatrixArithmetic.ThetaBoundsFromHalfPeriods) (hRelBound : ThetaMatrixArithmetic.EffectiveLieCentralizerBounds)
    (hMulLeftLe : GaloisCompositionAndLevelFourAction) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (g2 : HodgeDecomposition) (hComp10 : ValuationFieldModels) (hComp11 : hTwoLeShift) (hSizeBound9 : GrowthBounds.ReducedEntryBoundFromIntegralSize) (hDoubleG : PeriodMatrixStructure) (hDoubleBound : KernelTestSizeBound) {g M R₀ : ℕ}
    (G : GrowthBounds.Good g M R₀) : ∃ e, e ≤ GrowthBounds.E 15 R₀ ∧ GrowthBounds.kernelLevelBound g M e := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hRedBound2, c0, hcR, B, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  have hM := G.grading_rep.1
  have g1 := exists_lift_congr_pm_one hMulLeftLe theta_standard_rational c2 hM G.grading_rep.2.1 B G.is_galois_of_algebraic_alg_closed
  generalize admissibleFamilies g M = 𝒯 at B
  replace hSizeBound9 := hSizeBound9 g M R₀ G
  rw [← hRedBound2] at hSizeBound9
  obtain ⟨m, rfl⟩ := G.grading_rep.2.1
  obtain ⟨C, hCEq⟩ : ∃ C : ℝ, C = GrowthBounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, hKappaLe16, hn⟩ : ∃ n : ℕ, n ≤ GrowthBounds.E 5 R₀ ∧ |C| + (g + Fintype.card (SymplecticIndex g)) < 2 ^ n := ⟨_, le_rfl,
    GrowthBounds.lt_two_pow_of_le (GrowthBounds.real_le_E_succ_of_abs_le (k := 4) hR (by rw [hCEq]; have := le_refl (GrowthBounds.E 4 R₀); have := GrowthBounds.up (k := 4) (GrowthBounds.hMeetEstimate hR hκ); have := GrowthBounds.le_E_of_le 4 hκ; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))⟩
  rw [← hCEq] at hSizeBound9
  obtain ⟨κ, hBoundLe7, hDoubleBound⟩ := hDoubleBound g c c0 R₀ hR hκ hcR
  obtain ⟨a, hCardBound19, hRelBound⟩ := hRelBound (SymplecticIndex g) _ (hR.E 1) (GrowthBounds.hMeetEstimate hR hκ)
  rw [GrowthBounds.E_comp] at hCardBound19
  suffices h : ∀ (τ : CoordinateFamily g) k η, IsReduced3 c τ → Support2 (4 * m) k τ → HasIntegralHeightBound (4 * m) k τ η → ∃ N, KernelTestBounds τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, GrowthBounds.le_E_succ_of_Le (k := 14) hR (by have := GrowthBounds.up (k := 14) hKappaLe16; have := GrowthBounds.up (k := 14) hCardBound19; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (hComp11 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, arithmetic_action_inv_apply2 routing_lower_bound γ hk.1 ▸ (hComp11 g γ⁻¹ _).1 N cN, hN⟩
  clear hKappaLe16 hBoundLe7 hCardBound19 hCEq hRedBound2 hcR hκ hR G
  intro τ k η hr hk hh
  have hTransBound := hSizeBound9 τ k η hr hk hh
  obtain ⟨hInitialCondition, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (hDoubleG g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (overflow_le_bucket_capacity g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (theta_standard_rational g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_eq_ex_mul m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-hcLe2 τ) _ s s0).2.1 g (d2 g τ hk.1)) hI hInitialCondition (fun c => by
    have : (s • realOrder τ) (ThetaMatrixArithmetic.cellsFromWires c) = s * thetaConstantAtLevel (4 * m) τ fun i => ⟨c i * (2 * m), by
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
    (fun A hA => ((minLie g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | hcLe2 τ ∈ project2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-hcLe2 τ) _ _ t0).2.2 _ _ ((d0 _ _ (-hcLe2 τ) _ s s0).2.2 _ _ fun σ hσ N hN2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have hNDvdTwoMulSq : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (hComp10 g σ τ u N mk hN2).1, fun ψ h i j => hNDvdTwoMulSq.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((hComp10 g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => hNDvdTwoMulSq.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := hDoubleBound 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have hEtaLePowOne : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have hRankEtaLeSq : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd hEtaLePowOne hRankEtaLeSq ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have hTwoPowLePPow : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have hGAddCardNonneg : (0 : ℝ) ≤ g + Fintype.card (SymplecticIndex g) := by positivity
  refine pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2
    (add_le_pow_of_le_pows p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact add_le_pow_of_le_pows p2 hEtaLePowOne (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) hRankEtaLeSq x0 (by positivity)

theorem explicit_bound_level_sixteen (routing_lower_bound : GramDeterminantBounds) (hUniformization10 : LocalUniformization) (hEnergy8 : SubvarietyBasicProperties) (hBlockLie4 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (hFrame23 : GrowthBounds.ExplicitProjectionEntryBound) (theta_standard_rational : ThetaStandardAndRational) (hMulLeftLe : GaloisCompositionAndLevelFourAction)
    (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (dvd_of_hat_eq_zero : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds) (hComp11 : hTwoLeShift) (hGLe4 : LieSizeExponentBound) (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : FiniteOrbitRepresentatives) (zilber_pink_of_orthogonal_to_both : FieldDegreeOrbitBound) (all_statements_of_orthogonal_to_both : StepDescentProperty) {g M R₀ : ℕ}
    (G : GrowthBounds.Good g M R₀) : ∃ e, e ≤ GrowthBounds.E 16 R₀ ∧ GrowthBounds.dimensionDescentStep g M e := by
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth G
  obtain ⟨c, -, -, hRedBound2, c0, hcR, B, red, -⟩ := GrowthBounds.exists_bounded_theta_constants G
  have hM := G.grading_rep.1
  have g1 := exists_lift_congr_pm_one hMulLeftLe theta_standard_rational c2 hM G.grading_rep.2.1 B G.is_galois_of_algebraic_alg_closed
  generalize admissibleFamilies g M = 𝒯 at B
  obtain ⟨C, A, hKappaLe16, hA, hFrame23⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ GrowthBounds.E 12 R₀ ∧ C ≤ A ∧ GrowthBounds.projectionEntryBound g c C :=
    ⟨_, _, le_rfl, le_rfl, hFrame23 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, hBoundLe7, hEstimate13⟩ := hEstimate13 g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, hCardBound19, zilber_pink_of_orthogonal_to_both⟩ := zilber_pink_of_orthogonal_to_both g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', hKappaNe, hKappaSpec⟩ := T.kernel_test_transfer_bound routing_lower_bound hUniformization10 hEnergy8 hBlockLie4 map_arithmeticAction2 dvd_of_hat_eq_zero hComp11 hGLe4 c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (SymplecticIndex g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', GrowthBounds.le_E_succ_of_Le (k := 15) hR (by have := GrowthBounds.up (k := 15) hKappaLe16; have := GrowthBounds.up (k := 15) hCardBound19; have := GrowthBounds.up (k := 15) hKappaNe; have := GrowthBounds.up (k := 15) (GrowthBounds.hMeetEstimate hR hκ); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound),
    fun τ₀ k baseIndex X hk₀ hPosOne hDomination hNonzero hAdditionalBound => ?_⟩
  clear hKappaLe16 hBoundLe7 hCardBound19 hKappaNe hRedBound2 hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((hComp11 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, hActionBound⟩ := map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 γ).1
  obtain ⟨𝔫, hIndexSpec⟩ := e1 baseIndex
  have cm := (e2 τ₀ hk₀.1).1
  have hTransformedPos := ((hActionBound _ _ hIndexSpec).2.2 τ₀ hk₀.1).2.1 hPosOne
  have de := (hActionBound _ _ hIndexSpec).2.1 γ rfl X hAdditionalBound
  have hMapSpec := (hActionBound _ _ cm).1
  have fn := (hActionBound _ _ hIndexSpec).1
  rw [← (routing_lower_bound g).1] at cm hTransformedPos hMapSpec
  have back := fun N h => arithmetic_action_inv_apply2 routing_lower_bound γ hk₀.1 ▸ (hComp11 g γ⁻¹ (act2 γ.1 τ₀)).1 N h
  have hGammaMulInv : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := mul_eq_one_comm.1 (rat_matrix_inv γ)
  have le : 𝔫 ≤ partner (act2 γ.1 τ₀) := fun Y hY => by
    have e : intToRat γ.1 * (intToRat γ⁻¹.1 * Y * intToRat γ.1) * (intToRat γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv hGammaMulInv, ← mul_assoc, ← mul_assoc, hGammaMulInv, one_mul, mul_assoc, hGammaMulInv, mul_one]
    exact e ▸ (cm _).1 (hDomination ((hIndexSpec _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine hNonzero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (MatrixFamily g ℚ)
  generalize act2 γ.1 τ₀ = τ at *
  obtain ⟨v, hV, hVBound⟩ := hFrame23 𝔫 τ X hr hTransformedPos.1 de
  obtain ⟨τ₁, w, hTauRelation⟩ := t1 g 𝔫 τ X _ hTransformedPos.1 de.1 (hVBound _).1 (hVBound _).2
  obtain ⟨S, cS, hS⟩ := hEstimate13 τ X (Fintype.card (SymplecticIndex g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := abs_trace_symplectic_square_le v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (hV p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := zilber_pink_of_orthogonal_to_both τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨sigmaPrime, t', τ', u', a1, a2, a3, hMulLeftLe, hTransformRelation, hTransformBound⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk hTransformedPos de w hTauRelation
    obtain ⟨δ, hδ⟩ := red τ' hMulLeftLe.tgt
    exact ⟨τ', u', δ, hMulLeftLe, hS sigmaPrime t' τ' δ a1 a2 a3 hTransformRelation (by rw [hTransformBound]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((le_pow_of_le_pow cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), hMapSpec ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (partner τ₁).toSubmodule) (t := (partner τ).toSubmodule) (all_statements_of_orthogonal_to_both g 𝔫 _ τ τ₁ hTransformedPos le ne w hTauRelation), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := hKappaSpec 𝔫 τ τ₁ X N₁ hTransformedPos.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem siegel_entry_bound_holds : GrowthBounds.ReducedEntryBoundFromIntegralSize := reduced_entry_bound (preliminary_hypotheses.binaryField preliminary_hypotheses.hOneLe2)

theorem small_lattice_bound_holds : ThetaMatrixArithmetic.EffectiveMatrixSubspaceBounds := ThetaMatrixArithmetic.Z.effective_matrix_subspace_bounds preliminary_hypotheses.hR1

theorem explicit_bound_from_frame (f : Frame) : GrowthBounds.torsionLevelFromDescentBounds := assemble_relation_input_bundle (preliminary_hypotheses.blockBound f.hOneLeL4 f.estimates4 f.existsSubspace f.polyBounds f.hEnergy4 f.lift_spec4 f.hFrameSpec2) preliminary_hypotheses.auxFact

theorem tower_bound_from_frame (f : Frame) (hExplicitTower : GrowthBounds.TracePairingDivisibilityBound) : GrowthBounds.KernelAndDescentFromGrowthBounds := fun g M R₀ G => by
  have h := preliminary_hypotheses
  have c2 := h.hMulVec4 h.hA1
  have d := h.hTwoPowLe6 f.hOneLeL4 f.hSetup (h.hD1 f.hOneLeL4)
  have hFrame23 := explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds
  have hComp11 := h.shiftBound2 f.hL2 f.lieTransport
  have hGLe4 := lie_size_exponent_bound f.polyBounds hFrame23
  have hDoubleG := h.blockBound f.hOneLeL4 f.estimates4 f.existsSubspace f.polyBounds f.hEnergy4 f.lift_spec4 f.hFrameSpec2
  have P := ThetaMatrixArithmetic.bounded_pairing_denominator h.hA1 (h.auxChain h.hA1 (h.hGradient h.hA2) (h.annihilatorDescent h.hB1 h.hBLower2 h.wittPairRing h.substSystem) h.hOneLe2 c2
    (h.recursiveBound2 h.auxIndex2 c2) h.hDPos3) (h.diagonalEstimates h.hA1 (h.derivationDescent2 h.transcDerivations)) (h.valuativeCert h.hA1)
  obtain ⟨a, a1, a2⟩ := explicit_bound_level_fifteen f.hL2 f.polyBounds f.lift_spec4 d h.rootData5 (h.hD0 h.hA1) h.coreData
    (ThetaMatrixArithmetic.effective_lie_centralizer_bounds h.auxIndex2 ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds small_lattice_bound_holds hExplicitTower (h.euclideanPlane h.tensorPower h.hR1) (ThetaMatrixArithmetic.effective_trace_dual_denominator_bound P h.tensorPower) (ThetaMatrixArithmetic.effective_subalgebra_projection_bound h.tensorPower h.hR1)) f.hRealize c2
    (h.galoisInverse f.hOneLeL4 f.orbit_spec h.hF0) (h.galoisTransport2 f.lift_spec4 f.hScaleBound20 d) hComp11 siegel_entry_bound_holds hDoubleG (T.kernel_test_size_bound_proof f.existsSubspace f.hFrameSpec2 d small_lattice_bound_holds hGLe4 hDoubleG) G
  obtain ⟨b, b1, hB⟩ := explicit_bound_level_sixteen f.hL2 f.existsSubspace f.hEnergy4 f.hFrameSpec2 f.lieTransport hFrame23 d f.hRealize c2 small_lattice_bound_holds hComp11 hGLe4
    (h.heightCompare f.hOneLeL4 f.estimates4 f.polyBounds f.hRangeBound9 f.hSizeBound43 f.hLarge5 f.hEnergy4)
    (h.galoisStep f.hL2 f.estimates4 f.polyBounds f.lift_spec4 f.lieTransport f.orbit_spec f.hScaleBound20 (h.hK0 h.hR1) h.hK1)
    (T.finite_orbit_representatives_proof f.hOneLeL4 f.hL2 f.estimates4 f.existsSubspace f.polyBounds f.hEnergy4 f.lift_spec4 f.lieTransport hFrame23 d small_lattice_bound_holds hGLe4 (T.commutant_conj_entry_bound_proof f.hOneLeL4 f.hL2 f.polyBounds f.nestedBound4)
      (h.energyStep2 f.hOneLeL4 f.estimates4 f.existsSubspace f.hEnergy4 f.hFrameSpec2)) (T.field_degree_orbit_bound_proof f.hL2 d (h.hInput28 h.hOneLe2)) (h.lieDomainStep f.hOneLeL4 f.existsSubspace f.lift_spec4) G
  replace a1 := GrowthBounds.up (k := 30) a1
  replace b1 := GrowthBounds.up (k := 30) b1
  generalize GrowthBounds.E 30 R₀ = e at a1 b1 ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, hTau1, hAlphaLe, hOneLeSecond, hScaledSecond⟩ := hB τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, hTau1, hAlphaLe.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) b1)), hOneLeSecond, fun N₁ h =>
      (hScaledSecond N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) b1)⟩⟩

theorem uniform_bound_from_frame (f : Frame) (gatherAt : N.SiegelReductionBound2) : KernelTestTransferBound := fun g R₀ hR hκ => by
  have := N.siegelConstant_pos g
  obtain ⟨κ, β, H⟩ := T.kernel_test_transfer_bound f.hL2 f.existsSubspace f.hEnergy4 f.hFrameSpec2 f.lieTransport small_lattice_bound_holds (preliminary_hypotheses.shiftBound2 f.hL2 f.lieTransport)
    (lie_size_exponent_bound f.polyBounds (explicit_projection_entry_bound_proof f.hOneLeL4 f.polyBounds)) (c := 1 / N.reduce2 g) (by positivity)
    (fun τ h => ((gatherAt g).1 τ h).imp fun _ => (gatherAt g).2 _) (hR.E 1) (GrowthBounds.le_E_of_le 1 hκ) (by
      rw [one_div, inv_inv, N.reduce2]; exact Nat.cast_le.2 (GrowthBounds.le_E_one_of_Le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
  rw [GrowthBounds.E_comp] at β
  exact ⟨κ, GrowthBounds.up β, H⟩

end Siegel2.ThetaAndLieBounds
