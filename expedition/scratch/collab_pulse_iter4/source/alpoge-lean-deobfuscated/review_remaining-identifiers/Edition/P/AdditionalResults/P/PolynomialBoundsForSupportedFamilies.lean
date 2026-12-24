/- Reading edition
Establishes a polynomial bound in the field degree for supported Witt families and derives
the shared consequence from the numerical condition.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.E.ExplicitBoundsFinalAssembly

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P
open Siegel2 Siegel2.ThetaAndLieBounds ZilberPinkAssembly3 Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem TowerBounds3.change_support_weight_bound (hDoubleG : PeriodMatrixStructure) {g M R₀ : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hκ : g ≤ R₀) (hKernelLevelBound : GrowthBounds.kernelLevelBound g M R₀) (lt : GrowthBounds.dimensionDescentStep g M R₀)
    (ht : GrowthBounds.heightOrSubspaceAlt g M R₀) : ∃ b ≤ GrowthBounds.E 2 R₀, ∀ (τ : CoordinateFamily g) k, Support2 M k τ →
      ∃ N, KernelTestBounds τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ GrowthBounds.slotDegree (99 * r) R₀ ∧ ∀ (τ : CoordinateFamily g) k, Support2 M k τ → Module.finrank ℚ (partner τ) < r →
      ∃ N, KernelTestBounds τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, hA⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := le_pow_of_le_log_pow a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, GrowthBounds.tower_block_succ_bound hR (by
        rw [hA]; have := GrowthBounds.exponent_le_slotDegree (99 * r) R₀; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), fun τ k hk hr => ?_⟩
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
      · obtain ⟨N, cN, hN'⟩ := hKernelLevelBound τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((hDoubleG g τ hk.1).2.2.2.2 𝔫 hNormLeR nm nn) nm n0 nd
        obtain ⟨N₁, c1, hInductiveBound⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast hInductiveBound).trans
          (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (MatrixFamily g ℚ) + 1)
  replace β := β.trans (GrowthBounds.tower_le_E_two (GrowthBounds.le_E_one_of_Le hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (partner τ).toSubmodule))⟩

open GrowthBounds in
theorem consequence_of_shared_condition (num : NumericalBounds) : kernelBoundTransfer := by
  intro g R k τ s f o
  obtain ⟨hAckLeR, hSiegelConstLeR, hEvalNeg⟩ := s.2 g le_rfl
  have hM : 0 < level2 g := Nat.factorial_pos _
  have hFactorial := growth_at_twentieth_iterate g _ hM dvd_rfl
  have hERLe : E 80 (E 20 (level2 g)) ≤ R := by
    rw [E_comp]
    exact ((iterate_le_ack_five (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans hAckLeR
  clear hAckLeR
  generalize level2 g = M at hM hFactorial hERLe
  generalize E 20 M = b at hFactorial hERLe
  have hBaseBound := hFactorial.hundred_le_lam
  obtain ⟨e1, e2⟩ := tower_bound_from_frame J.dyadic_theta_frame lie_congruence_divisibility g M b hFactorial
  have lv : uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hFactorial.dvd, ⟨_, hFactorial.grading_rep, J.mem_admissible_iff g M hM⟩, hFactorial.is_galois_of_algebraic_alg_closed, _, e1⟩
  have h := J.htBound6 g M _ lv ⟨hFactorial.mono (le_E 30 b), e1, (combined_hypotheses.eqn (uniform_height_key_assembly ⟨⟩) combined_hypotheses.cut g M b hFactorial lv).mono (up le_rfl)⟩
  rw [E_comp] at h
  obtain ⟨β, hβ, key⟩ := TowerBounds3.change_support_weight_bound (dyadic_theta_transfer ⟨⟩) (hBaseBound.E _) (le_E_of_le _ hFactorial.le_bound) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_comp] at hβ
  replace hβ : β ≤ R := (up hβ).trans hERLe
  obtain ⟨C, hC, hCSpec⟩ := T.field_degree_orbit_bound_proof gram_bounds (theta_standard_rational2 ⟨⟩) (preliminary_hypotheses.hInput28 preliminary_hypotheses.hOneLe2) g M _ _ hFactorial.base hM b hBaseBound hFactorial.le.1 hFactorial.le.2
  have hBoundLeR : 8 * M ^ 2 * C ≤ R := le_trans (up (le_E_succ_of_Le (k := 1) hBaseBound
    (Le.mul (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub (le_E_of_le 1 hFactorial.le.1)) Le.discriminant_estimates_le_bound)) (Le.pairSub hC)))) hERLe
  clear hERLe h e1 e2 hC
  have pr := isPrimitiveRoot_level hM
  have hIntegral : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional hIntegral
  have hFinrankLe : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank hIntegral, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := hCSpec τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ scale2 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ hFinrankLe)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (hBoundLeR.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ scale2 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := hFactorial.red.1 τ o.1
  have hRed := hFactorial.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (two_le_shift ⟨⟩ g γ τ).1 N cN
  have hNPos : (0 : ℝ) < Siegel2.N.reduce2 g := by exact_mod_cast Siegel2.N.siegelConstant_pos g
  obtain ⟨κ, hκ, hKappaSpec⟩ := lie_size_exponent_bound projection_structure_bounds explicit_projection_entry_bound g _ (one_div_pos.2 hNPos) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast hSiegelConstLeR)
  have l : (N + 2) ^ κ ≤ scale2 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, hRed, a1, fun x m => Submodule.span_mono ?_
    ((hKappaSpec 𝔥 _ ((block_lie_products_holds g _).2.1 𝔥 a1.1).1).1 N hRed a2 m)⟩
  rintro y ⟨hOneLeY, z, y2, hCubeAux⟩
  exact ⟨hOneLeY, z, y2, fun i j => (hCubeAux i j).trans (by exact_mod_cast l)⟩

end TorsionPoints2.P
