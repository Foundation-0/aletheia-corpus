/- Reading edition
Assuming a perturbation distance bound, shows that within admissible chain gluing data the
Gram pairing between a lifted reduction point and a summed bounded-step evaluation is at
most 1/(2T).
-/

module
public import P.AuxiliaryBounds.A.AffineChainPerturbationBounds
public import P.AuxiliaryBounds.A.AffineChainGramTransfer
public import P.AuxiliaryBounds.P.PartitionStagePairingSumBound
public import P.AuxiliaryBounds.C.ChainInitialAndTailApproximation
public import P.ZeroEstimates.D.DisjointSwapRenamingConstruction
public import P.AuxiliaryBounds.C.ChainGluingCoordinateRestriction
public import P.AuxiliaryBounds.B.BinaryEntropyAndScaleMonotonicity
public import P.ZeroEstimates.Q.QuantitativeAlphaUpperBound
public import P.AuxiliaryBounds.L.LevelDataDigitApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_level_data_digit_bound (hR : ZeroEstimates.Field.Quantitative2.PerturbationDistanceBound L) : ∃ c : ℕ, ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc sc' : InfiniteDepthScaling)
    (g : ExtendedGridPoint) (p₀ : Place2 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.AdmissibleScale w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.stepModulus k) sc'.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc'.τ ε₀)
      (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc'.ω τ' (G.M k) sc'.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : SampleDomain → ResidueVector w.D (G.stepModulus k)), Uniform2 X → norm2 ((shiftedFamily4 r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.totalLift, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.supportedSet ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
        ((stepFamily2 (G.n - k) k τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M k) (G.largeRecursionAtLevel k o))) →
    pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
             (coneSum Finset.univ fun τ' => (stepFamily2 G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, hFirstConstant⟩ := dist_chain_affine_le_of_perturbation hR
  obtain ⟨c₂, hSecondConstant⟩ := dist_rename_affine_le_of_perturbation hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ heBound hnNonneg hMBound shiftedFamily4 stepFamily2 hBound N₀ _ hN₀ hNZeroAux hA κ hκ hKappaAux hpos
  obtain ⟨A, hANonneg, hASwapCondition, hAAux⟩ := hA
  have hF₁ : G.AdmissibleScale w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.mono39 (by omega)
  have hF₂ : G.AdmissibleScale w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.mono39 (by omega)
  have hAdmissibleFour : G.AdmissibleScale w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.mono39 (by omega)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTPrime : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_T
  have hBetaNonneg : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hOneLeD : (1 : ℝ) ≤ d := by
    rw [hd, w.card_index_eq_finrank2]
    exact_mod_cast Module.finrank_pos
  have hDLeSize : d ≤ w.supportedSet := w.card_index_le_scale
  have hSizeTenthLeTPrime : w.supportedSet ^ 10 ≤ sc'.T := hF.compat13.2.2.2
  have hOneLeSize : (1 : ℝ) ≤ w.supportedSet := le_trans hOneLeD hDLeSize
  have hSizeLeTSq : w.supportedSet ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact hSizeTenthLeTPrime
  have hAutCardEqD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.card_index_eq_finrank2]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have hTPrimeFourthLeU : sc'.T ^ 4 ≤ (G.u : ℝ) := hAdmissibleFour.hPowerLower5
  have hUPos : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) hTPrimeFourthLeU
  have hNLeTPrime : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have hNDivULeInvPow : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hUPos]
    have hInvPowMulTPrimeFourth : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans hNLeTPrime h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := hInvPowMulTPrimeFourth.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left hTPrimeFourthLeU (by positivity)
  have hMZeroPos : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have hRatioMZeroLeInvPow : (G.N : ℝ) * w.supportedSet ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hMZeroPos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hAAux
  set errorBound : ℝ := (G.n : ℝ) / G.u + G.N * w.supportedSet ^ 2 * A * N₀ / G.M 0 with hTauAux
  have hErrorNonneg : 0 ≤ errorBound := by positivity
  have hErrorLeTwiceInvPow : errorBound ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have hTwiceInvPowLeHalf : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans hHundredLeT (le_self_pow₀ hOneLeT (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : errorBound ≤ 1 / 2 := le_trans hErrorLeTwiceInvPow hTwiceInvPowLeHalf
  obtain ⟨gc, yLow, hSign, hNondegB, hYProperty⟩ := G.exists_disjoint_support_swaps hN₀ hANonneg hASwapCondition
  have hB := hFirstConstant w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ shiftedFamily4 stepFamily2
  have hsplit := dist_chain_initial_box_tail_le w G C hF hnNonneg stepFamily2
  have hB' : dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂
        G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂
        G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)))
        ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.stageFactor p₀).center_properties _ _).1.trans (Filtration2.dist_truncation_le (w.stageFactor p₀).mass_eq_one _ _)).trans ?_
      rw [MetricCone.dist_smul_smul, Real.coe_toNNReal _ hBetaNonneg, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit hBetaNonneg
    have h2 := dist_triangle ((w.stageFactor p₀).nu2 (g.β.toNNReal • (G.initialApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2 ⊞₂
        G.tailApproximantSum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2)))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4))
    linarith
  have hS : ∀ j < G.N, dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (gc j • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)))
      ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    hSecondConstant w sc' g p₀ τ₀ τ₁ (G.restrictToCoordinate j hj) C G₀ e₀ ε₀ (hF₂.restrictToCoordinate j hj) shiftedFamily4 (gc j) (fun k hk => (hSign j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
    nlinarith
  have hDLogNZeroSumLeTPrime : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := affine_transfer_estimate w sc' g p₀ G C shiftedFamily4 stepFamily2 hnNonneg N₀ gc yLow hYProperty (fun j hj => hNondegB.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos hDLogNZeroSumLeTPrime hu
  have hvol := ((w.stageFactor p₀).center_properties
    (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) 0).2.1
  have hLogCopySumCardLeT : Real.log (Fintype.card (ResidueVector w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hNZeroAux
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have hInvTCubeLeOne : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hsum := ZeroEstimates.Field.Quantitative2.card_mul_partition_pairing_le w p₀ _ hvol (fun (j : Fin G.N) => yLow j) hNondegB hTPos.le hLogCopySumCardLeT hε hInvTCubeLeOne (fun j => hcop j j.2)
  have hX : norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold ChainGluingData.exists_renaming_shift_digit
    have h0 := ZeroEstimates.boxSum_zero2 (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc norm2 (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 => (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (G.X indexAut2.1))
        = dist (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 => (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (G.X indexAut2.1))
            (coneSum (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ indexAut2 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (G.X indexAut2.1)) 0 :=
          dist_finset_box_sum_le_sum_dist _ _ _
      _ ≤ ∑ indexAut ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun indexAut2 hMemProduct => hBound _ _ _ _
            (G.nondegenerate_x_coord (Finset.mem_range.1 (Finset.mem_product.1 hMemProduct).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [hAutCardEqD]
  have hD : dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ImportedChain.o ≤
      g.β * norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) := by
    rw [(w.stageFactor p₀).dist_center_origin]
    calc norm2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4).center2
        ≤ norm2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) :=
          Filtration2.norm_truncation_le (w.stageFactor p₀).mass_eq_one _
      _ = g.β * norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) := by
          rw [MetricCone.normOf_smul, Real.coe_toNNReal _ hBetaNonneg]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos hTPos a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ hOneLeT hab
  have hErrorTermBound : entropyScale errorBound sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : errorBound ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans hErrorLeTwiceInvPow (key _ _ (by norm_num))
    have hErrorMulTPrimeBound : errorBound * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc errorBound * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right hErrorLeTwiceInvPow (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := EntropyBounds.conditionalEntropy_le_two_mul hErrorNonneg hε.le hu hx hErrorMulTPrimeBound
    linarith
  have hF0 : 0 ≤ entropyScale errorBound sc'.T := Real.sqrt_nonneg _
  have hFourLeLogHundred : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have hTwelveLeLogU : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hTPrimeFourthLeU
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) hHundredLeTPrime
    linarith
  have hUPowLeMZero : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [ChainGluingData.M, ChainGluingData.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have hTwiceNLogULeLogMZero : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) hUPowLeMZero
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hDNonneg : (0 : ℝ) ≤ d := by linarith
  have hGNonneg : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hScaledNDLeT : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg hGNonneg hDNonneg) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left hTwiceNLogULeLogMZero hDNonneg
    have hNDLogExpand : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right hGNonneg hOneLeD
  have hScaledNDKappaTLeOne : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact hKappaAux
  have hNormFromZeroNonneg : 0 ≤ norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4) := dist_nonneg
  exact AlphaBound.alpha_le_inv_two_mul_scale (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := entropyScale errorBound sc'.T)
    (X := norm2 (G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4))
    (D := dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ImportedChain.o)
    (distBound := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (epsAux2 := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.supportedSet) hHundredLeT hT' hN1 hN2 hβ heBound hGNonneg hnm hScaledNDLeT hκ hScaledNDKappaTLeOne hF0 hErrorTermBound hNormFromZeroNonneg hX
    dist_nonneg hD le_rfl le_rfl (by linarith) hSizeLeTSq hsum

end ZeroEstimates.Field.ChainGluingData
