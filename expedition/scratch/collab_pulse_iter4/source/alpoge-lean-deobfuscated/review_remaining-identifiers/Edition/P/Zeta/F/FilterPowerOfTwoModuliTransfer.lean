/- Reading edition
Combines band approximant existence and a perturbation distance bound to transfer a
graded-family domination estimate from power-of-two moduli at an auxiliary scale to the
target filter parameters.
-/

module

public import P.Zeta.D.DyadicLowHighSplittingEquivalence
public import P.Zeta.L.LowDigitShiftWithoutCarry
public import P.Zeta.C.CoordinateSplittingApproximation
public import P.Zeta.A.AggregatedParameterErrorBound
public import P.Zeta.D.DyadicModulusProjectionBound
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem transfer_from_pow_two_moduli (hH : BandApproximantExists) (hR : PerturbationDistanceBound) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : InfiniteDepthScaling) (g' : ExtendedGridPoint), 4 * radius9 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → ScaleBounds7 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, isModuliDominated ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, radius9 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.schemeTensor j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.VanishingWeights sc' (2 ^ k i) (ZeroEstimates.Cone.prefixProfile sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData))
        (simplexFamily (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : CoordIndex2 κ m → ZMod (2 ^ sc'.n)) (x : weightedSimplex 𝓔 N) =>
          fun α => A α + ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (StructuralData.scaledPartitionFamily (5 * m : ℝ≥0)) (simplexFamily (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨topExponent, topConstant, hTop⟩ := proj_dist_sq_le_of_dyadic_modulus hH hR
  refine ⟨topExponent + 10, topConstant + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N hNNeZero ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound R hR1 hSqBound sc' g' hn' hEPrime hω hT' hG hβ
    he1 heBound4 k hBoundAll2 hEntry3 hCast hUpper13 hSmoothAt htRange J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, hBetaLower, -⟩ := hEPrime.width_params_exist
  obtain ⟨hTPowLower, -, -⟩ := hEPrime.prime_power_scale_of_bounds
  have hHundredLeTPrime : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_T
  have hOneLeTPrime : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) hHundredLeTPrime
  have hOneLeBetaPrime : 1 ≤ g'.β := le_trans (one_le_pow₀ hOneLeTPrime) hBetaLower
  have hOneLeBetaMulT : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le hOneLeBetaPrime hOneLeTPrime
  have hWidthParams : ScaleConditions2 topConstant sc' g' := ScaleConditions2.mono (by omega) hEPrime.width_params_exist
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeTPrime (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hTPrimeNonneg : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) hOneLeTPrime
  have hTPrimePowNonneg : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPrimeNonneg _
  have hLogTwoPowBound : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact hEntry3 i
  have htop : ∀ i, ∀ B : SampleDomain → ZMod (2 ^ k i), Uniform2 B →
      dist (stabilizerProj (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • partitionValue w.A.toEquivariantModel fun o => (B o).val / 2 ^ sc'.n))
        (partitionValue w.A.toEquivariantModel fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ topExponent * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (topConstant * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (topConstant * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((topConstant + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ hOneLeBetaMulT (Nat.mul_le_mul_right (sc'.n + 1) (by omega : topConstant ≤ topConstant + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (hSmoothAt i)
    have hTwoPowLeExpT : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [hLogTwoPowBound i, hrp, hTPrimePowNonneg])
    have h1 := hTop w sc' g' hWidthParams (by rw [hT']; exact he1) (by rw [hT']; exact heBound4) (k i) (hUpper13 i) hY hTwoPowLeExpT
    rw [htRange] at h1
    exact h1 (J i) B hB
  clear hTop
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast hUpper13 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := hLogTwoPowBound 0
  have hLogCastTwoPowBound : ∀ α : CoordIndex2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact hLogTwoPowBound α.2
  have hLogCastTwoPowNonneg : ∀ α : CoordIndex2 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, hSigmaAux, hτ1, hnum⟩ := CoordinateSplitting3.combined_error_bound (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (CoordIndex2 κ m) : ℝ)) (R := max radius9 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : CoordIndex2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (topExponent : ℝ))
    hTPowLower hS.theta_ge_hundred
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hS.baseLe2)
    (by positivity) (by push_cast; linarith only [hMLeTheta])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.kappaLe (by linarith only [hMLeTheta]) (by positivity) (by linarith only [hOneLeTheta])
      nlinarith only [h1, hOneLeTheta])
    (le_max_right _ _)
    (by rcases le_total radius9 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => hLogCastTwoPowNonneg α)
    (by
      calc ∑ α : CoordIndex2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : CoordIndex2 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [hLogCastTwoPowBound α, hTPrimePowNonneg]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.cBound; push_cast at this; linarith only [this])
  have h1 := TransferCertificate.le_comap_equiv_left hle (CoordinateSplitting3.splitEquiv2 (κ := κ) hUpper13)
  have hM := TransferCertificate.asympMonotone_comap (TransferCertificate.uniform_fibers_equiv (CoordinateSplitting3.splitEquiv2 (κ := κ) hUpper13))
    (TransferCertificate.asympMonotone_smul3 (5 * m : ℝ≥0) (PrimePowerApproximation.asympMonotone_stack (sc := sc') hEPrime.prime_power_scale_of_bounds (by rwa [hT'] at hσ ⊢)
      (Q := fun α : CoordIndex2 κ m => 2 ^ k α.2) (fun α => by linarith only [hLogCastTwoPowBound α, hTPrimePowNonneg]) (fun α => J α.2) le_rfl))
  have h2 := TransferCertificate.le_of_action_mostly_eq h1 (CoordinateSplitting3.shiftLow_bijective 𝓔 N) hSigmaAux hτ1
    (by
      first
      | exact CoordinateSplitting3.card_shift_disagreement_le (κ := κ) (N := N) hUpper13 (𝓔 := 𝓔) hAbsBound
      | (convert CoordinateSplitting3.card_shift_disagreement_le (κ := κ) (N := N) hUpper13 (𝓔 := 𝓔) hAbsBound using 4 <;> rfl)
      | (convert CoordinateSplitting3.card_shift_disagreement_le (κ := κ) (N := N) hUpper13 (𝓔 := 𝓔) hAbsBound using 2 <;> simp)) hM
  have h3 := TransferCertificate.add_le_two_pow h2 (TransferCertificate.BalancedActionPullback.le_reweight_top_of_invariant (w := w) (CoordinateSplitting3.shiftLow_bijective 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := TransferCertificate.le_push_left (actPair := fun (A : CoordIndex2 κ m → ZMod (2 ^ sc'.n)) (x : weightedSimplex 𝓔 N) =>
      fun α => A α + ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := TransferCertificate.le_of_close_left h4 (CoordinateSplitting3.push_split_controlledApprox hUpper13 J (5 * m : ℝ≥0) htop)
  have hz : TransferCertificate.ControlledApprox (TransferCertificate.add (simplexFamily (w := w) 𝓔 N ϖ R) TransferCertificate.topPath) (simplexFamily (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [TransferCertificate.add, StructuralData.addFamily, TransferCertificate.topPath]
  have hIntermediateBound := TransferCertificate.le_of_close_right h5 hz
  refine TransferCertificate.le_mono_error2 hIntermediateBound ?_
  have hThetaTenLeHigherPow : Θ ^ 10 ≤ Θ ^ (topExponent + 10) := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hNegPowNonneg : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact hTPrimeNonneg) _
  rw [hT'] at hnum
  simp only [PrimePowerApproximation.lowDigitSum]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right hThetaTenLeHigherPow hNegPowNonneg]

end ZetaTheory.Filter
