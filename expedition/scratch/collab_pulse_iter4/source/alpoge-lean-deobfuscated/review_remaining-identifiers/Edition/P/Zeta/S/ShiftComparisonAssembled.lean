/- Reading edition
Combines band approximations for every index with bounded injectivity and logarithmic
modulus constraints to show the shifted lifted family is comparable to a scaled stack of
approximants with explicit error.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.T.ThresholdCutApproximatesResidual
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.R.ReweightAlgebra
public import P.Zeta.S.ShiftTransferLemmas
public import P.Zeta.B.BandApproximantsExist
public import P.Zeta.E.ElementaryPowerAndPartitionHelpers

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ShiftComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

theorem shift_comparison_assembled (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ cSize2 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet cSize2 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (CoordIndex2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q ((bandBlockWeight η m α.2).toBoundedStep h η),
          Le (addLiftMod 𝓔 N Q) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)
            (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ cs ≤ N →
          ((cSize2 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight hS.baseGridPoint kl kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
          Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) e₁) →
      AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) S Λ e → HasUniformPathApproximation (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) R' D o →
      PrimePowerApproximation.UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) (projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9) := by
  classical
  refine ⟨0, fun ce _ cSize2 cs => ?_⟩
  obtain ⟨baseThreshold, hE⟩ := BandApproximants.exists_band_approximation hH ce
  refine ⟨1, max baseThreshold 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 hSSpec U δ e₁ S Λ e R' D o hNY hStepLe hStepAux hS1 hS2 hLambdaNonneg hLambdaLower hD0 hD1
    hR1 hRLeVarpiT hδ he₁ he ho hQZeroSpec6 hSetBound hEstimateStep hConclusionAux2
  set c : ℕ := max baseThreshold 20000 with hcEq
  have hBaseThresholdLeC : baseThreshold ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hS.hThetaPowBound
  have hTi : PrimePowerApproximation.isAdmissible2 sc := hS.prime_power_scale_of_bounds
  have hThreeLeT : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hThreeLeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    have := Real.exp_one_lt_d9
    linarith
  have hThetaPowLeTOfLe : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ hOneLeTheta hk) hThetaPowLeT
  have hThetaCubeLeTThousandth : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := BaseMiscLemmas.le_rpow_inv_of_pow_le2 (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact hThetaPowLeTOfLe _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have hThetaTenLeTTwoThousandth : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := BaseMiscLemmas.le_rpow_inv_of_pow_le2 (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact hThetaPowLeTOfLe _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have hTTwoThousandthLower : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeTheta 10)) hThetaTenLeTTwoThousandth
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hLogTLeScaledRoot : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow hTPos _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have hFortyLogTLeTThousandth : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right hTTwoThousandthLower (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have he1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := Real.rpow_nonneg hTPos.le _
  have hLowDigitSumOneLeSix : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    simp only [PrimePowerApproximation.lowDigitSum]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hDoubleLowDigitSumLe : 2 * PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    simp only [PrimePowerApproximation.lowDigitSum]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add hTPos]
      congr 1
      ring
    have hTRootLePowDiff : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg hTPos.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) hTRootLePowDiff) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have hKappaPos : 0 < κ := by
    rw [hS.hKeyEq]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (CoordIndex2 κ m) := ⟨(⟨0, hKappaPos⟩, 0)⟩
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.hKappaLeTheta
    have hm := hS.hmLeTheta2
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) hThetaNonneg
    have hThetaAddOneLeSq : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left hThetaAddOneLeSq hThetaNonneg) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (CoordIndex2 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (CoordIndex2 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.alphaSizeBound
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.epsBound])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast hKappaPos
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have hTwoLeTPow : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ hOneLeT (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := hTwoLeTPow
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg hTPos.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 := by
    obtain ⟨e0, he0⟩ := hSSpec.1
    have hb := hSSpec.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, hKappaPos⟩, 0)
    have hTwoLeN : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have hEntryNeZero : gridLiftInt 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, hKappaPos⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, hKappaPos⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, hKappaPos⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((gridLiftInt 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, hKappaPos⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hEntryNeZero
    linarith
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.scale9.hPowLeH
  have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos.le hOneLeH
  have hTFourLePow : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ hTPos.le hTLeHT 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have hScaledTPowNonneg : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) hTFourLePow
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left hScaledTPowNonneg hA1) hNY
  have hΓ : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (CoordIndex2 κ m) := by
      simp [weightedSimplex, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hCardEPos : (0 : ℝ) < 𝓔.card := by exact_mod_cast hSSpec.1.card_pos
    have hNPos7 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul hCardEPos.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLargeQSpec : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.VanishingWeights sc Q ((bandBlockWeight η m i).toBoundedStep h η)) :=
    fun Q _ => hE c hBaseThresholdLeC 1 B x w sc h η ε Θ m κ kl logTwoSteps N R hS Q
  haveI : Nonempty ↥𝓔 := hSSpec.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : StructuralData w (CoordIndex2 κ m → ZMod N), y = push (comap2 (Equiv.prodComm (CoordIndex2 κ m → ZMod N) ↥𝓔)
      (TransferCertificate.uniform_fibers_equiv _) (reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R))) := ⟨_, rfl⟩
  have hScaledFamilyApprox : PrimePowerApproximation.UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) (StructuralData.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + PrimePowerApproximation.lowDigitSum sc 6 + 2 * PrimePowerApproximation.lowDigitSum sc 1) := by
    intro Q _ hQq hBounds13 J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, hQZeroDef⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [hQZeroDef]; exact pow_ne_zero _ two_ne_zero⟩
    have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogTwoLtOne : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hUNonneg : 0 ≤ U := le_trans (by positivity) hStepLe
    have hLogQZeroEq : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [hQZeroDef, Nat.cast_pow, Real.log_pow]
      norm_num
    have hLogQZeroLeU : Real.log (Q₀ : ℝ) ≤ U := by
      rw [hLogQZeroEq]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg hUNonneg hLogTwoPos.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 hLogTwoPos.le
        _ = U := div_mul_cancel₀ U hLogTwoPos.ne'
    have hUSubOneLeLogQZero : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [hLogQZeroEq]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hLogTwoPos] at h1
      linarith
    have hZeroIndexBounds := hBounds13 (⟨0, hKappaPos⟩, 0)
    have hLogQZeroLower : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [hZeroIndexBounds.1, hZeroIndexBounds.2]
    have hQZeroPos : (0 : ℝ) < Q₀ := by
      rw [hQZeroDef]
      positivity
    have hExpLeQZero : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := BaseMiscLemmas.exp_le_natCast_of_le_log hQZeroPos hLogQZeroLower
    have hProductLeQZero : (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c ≤ Q₀ := le_trans hNY hExpLeQZero
    have hScaledTPowLeQZero : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo hExpLeQZero
    have hLogQZeroUpper2 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q₀ ((bandBlockWeight η m α.2).toBoundedStep h η) :=
      fun α => Classical.choice (hLargeQSpec Q₀ hScaledTPowLeQZero hLogQZeroLower hLogQZeroUpper2 α.2)
    have H1 := hQZeroSpec6 Q₀ ⟨e₀, hQZeroDef⟩ hProductLeQZero hLogQZeroLower hLogQZeroLeU J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : CoordIndex2 κ m, Nonempty (w.VanishingWeights sc Q' ((bandBlockWeight η m α.2).toBoundedStep h η)) := by
      intro Q' _ hQQ' hQPrime5 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact hLargeQSpec Q' (le_trans hScaledTPowLeQZero h1) (le_trans hLogQZeroLower (Real.log_le_log hQZeroPos h1)) hQPrime5 α.2
    have ht : ∀ (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := hSSpec.2.2 (γ.1, 0) α
      have hr : gridLiftInt 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [gridLiftInt]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (cSize2 : ℝ) ^ m * ((κ : ℝ) * m) ^ cSize2 * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left hTFourLePow (by linarith)
        _ ≤ Q₀ := hProductLeQZero
    have H2 := ShiftTransfer.le_shift_of_approx (p := fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have hScaleM := le_smul H2 (m : ℝ≥0)
    have hiff : ∀ a a' : weightedSimplex 𝓔 N, (fun (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have hNPos7 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ hNPos7 h1
      · intro hh
        funext α
        simp only [hh]
    have hFstScaledEq : reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) =
        add (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (GradedFlag.scaledPartitionFamily2 (5 * m : ℝ≥0) (Prod.fst : weightedSimplex 𝓔 N → ↥𝓔)) :=
      ReweightAlgebra.gradedFamily_ext rfl
    have hFstScaledEq2 : reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) =
        add (StructuralData.smul (m : ℝ≥0) (GradedFlag.scaledPartitionFamily2 (w := w) 5
          (fun (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => -((N : ℤ) * γ.1.1 α)))) (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) := by
      apply ReweightAlgebra.gradedFamily_ext
      funext X
      show (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R).Y X ⊞₂ (5 * m : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • partitionValue w.A.toEquivariantModel
          (fun o => (fun (γ : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R).Y X
      rw [MetricCone.box_comm, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (BaseMiscLemmas.partitionElement_congr_kernel X _ (Prod.fst : weightedSimplex 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (addLiftMod 𝓔 N Q₀) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData))
        (reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R))
        (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
      rw [hFstScaledEq]
      exact le_add_right2 H1 _
    have h₂ : Le (fun (B : CoordIndex2 κ m → ZMod Q₀) (γ : weightedSimplex 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData))
        (reweight (5 * m : ℝ≥0) Prod.fst (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R)) ((m : ℝ≥0) * PrimePowerApproximation.lowDigitSum sc 6) := by
      rw [hFstScaledEq2]
      exact le_add_right2 hScaleM _
    have h₃ := le_comp h₁ h₂
    have h₄ := le_comap_right h₃ (TransferCertificate.uniform_fibers_equiv (Equiv.prodComm (CoordIndex2 κ m → ZMod N) ↥𝓔))
    have h₅ : Le liftAdd (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)) y₀
        (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)) + (m : ℝ≥0) * PrimePowerApproximation.lowDigitSum sc 6) := by
      rw [hy₀]
      refine le_push_right (fun a p => ?_) h₄
      funext α
      simp only [addLiftMod, gridLiftInt, liftAdd, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := le_smul h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have hInvSmulSmulEq : StructuralData.smul ((m : ℝ≥0)⁻¹) (StructuralData.smul (m : ℝ≥0) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)) =
        StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData := by
      apply ReweightAlgebra.gradedFamily_ext
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [hInvSmulSmulEq] at h₆
    have h₇ : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) (StructuralData.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + PrimePowerApproximation.lowDigitSum sc 6) * Real.sqrt (Fintype.card (CoordIndex2 κ m))) := by
      refine le_mono_error2 h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have hCastMNeZero : (m : ℝ) ≠ 0 := by positivity
      have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (CoordIndex2 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have hInvMNonneg : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)) + m * PrimePowerApproximation.lowDigitSum sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (CoordIndex2 κ m))) + PrimePowerApproximation.lowDigitSum sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ hCastMNeZero, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (CoordIndex2 κ m)) + PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt (Fintype.card (CoordIndex2 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right hLowDigitNonneg hM1
            linarith
        _ = (δ + PrimePowerApproximation.lowDigitSum sc 6) * Real.sqrt (Fintype.card (CoordIndex2 κ m)) := by ring
    have hq4 : ∀ α : CoordIndex2 κ m, ((fun _ : CoordIndex2 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have hQMulTFourLeQZero : ∀ α : CoordIndex2 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : CoordIndex2 κ m => Q₀) α : ℝ) := by
      intro α
      have hQPos2 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos hQZeroPos, Real.log_mul hQPos2.ne' (by positivity), Real.log_pow]
      have := (hBounds13 α).2
      push_cast
      linarith
    exact PrimePowerApproximation.transfer_le (Q₀ := fun _ : CoordIndex2 κ m => Q₀) (Q := Q) hTi hσ (StructuralData.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => hLogQZeroUpper2) J₀ h₇ hq4 hQMulTFourLeQZero J
  have hA2 := PrimePowerApproximation.dominates_valuation_smul hTi hσ hU' ((5 : ℝ≥0)⁻¹) (StructuralData.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ hBounds13 α => by
      have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact hLargeQSpec (Q α) (le_trans hlo (BaseMiscLemmas.exp_le_natCast_of_le_log hQPos (hBounds13 α).1)) (hBounds13 α).1
        (le_trans (hBounds13 α).2 hU') α.2) hScaledFamilyApprox
  have hp : (fun α : CoordIndex2 κ m => (5 : ℝ≥0)⁻¹ • (bandBlockWeight η m α.2).toBoundedStep h η) =
      fun α => (fifthBandBlockWeight η m α.2).toBoundedStep h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, WeightSystem.toBoundedStep, fifthBandBlockWeight]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : StructuralData.smul ((5 : ℝ≥0)⁻¹) (StructuralData.smul ((m : ℝ≥0)⁻¹) y₀) = projectedBaseFamily (w := w) 𝓔 N (twoFifths h) R := by
    apply ReweightAlgebra.gradedFamily_ext
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold PrimePowerApproximation.UniformStackApproximation at hA2 ⊢
  intro Q _ hQq hBounds13 J
  refine le_mono_error2 (hA2 Q hQq hBounds13 J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (CoordIndex2 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end ZetaTheory.Base.ShiftComparison
