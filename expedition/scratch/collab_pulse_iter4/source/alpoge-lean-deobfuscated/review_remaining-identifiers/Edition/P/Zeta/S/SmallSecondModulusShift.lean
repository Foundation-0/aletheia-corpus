/- Reading edition
Shows that when a second modulus N1 is at most N/T¹⁰, the digit-shift map stays related by
the lift relation to the base family, under the standing parameter hypotheses.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
import P.Zeta.C.ControlledApproxScalingLemmas
import P.Zeta.F.FilterParameterMonotonicity
import P.Zeta.S.ShiftComparisonAtNodes
import P.Zeta.S.SmallModulusFilteredBase
import P.Zeta.L.LocalRadiusFilteredBound
import P.Zeta.L.LevelAbsorbsConstant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem digitShift_le_of_small_modulus : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (StructuralData.scaledPartitionFamily (5 * m : ℝ≥0))
        (PrimePowerApproximation.lowDigitSum sc 6) := by
  obtain ⟨C₁, c₁, hFirstBound⟩ := exists_filtered_bound_local_scaling
  obtain ⟨c₂, hfl⟩ := ShiftLe.exists_shift_le
  obtain ⟨C₃, c₃, hThirdBound⟩ := FilteredBase.exists_filtered_shift_base
  obtain ⟨c₄, hFourthBound⟩ := LocalRadius.exists_local_filtered_radius
  obtain ⟨factorExponent, hfac⟩ := ZeroDensity.exists_levels_absorb_constant (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + factorExponent, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hSizeAux 𝓔 hinj radius9 hAbsBound hLogBound R hR1 hSqBound N₁ _ hN₁
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hSizeAux.theta_ge_hundred]
  obtain ⟨hTLeWeight, hFactorBound⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps _ hSizeAux
  have hThetaPowLeT : Θ ^ c₁ ≤ sc.T := (hSizeAux.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + factorExponent)).baseLe2
  have hWeightThetaPowLeR : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (nnreal_mul_pow_mono ϖ hOneLeTheta (by omega)) hR1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowLeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hOneLeWeight : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans hOneLeT hTLeWeight
    exact_mod_cast h
  have hz : ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    hThirdBound _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps _ hSizeAux (by omega) 𝓔 hinj radius9 hAbsBound hLogBound R hR1 v
  have hp := hFourthBound _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps _ hSizeAux N₁
  have hle : ∀ v, Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (filterFamily (w := w) m v (gridLiftInt 𝓔 N)) (StructuralData.scaledPartitionFamily (m : ℝ≥0))
      (PrimePowerApproximation.lowDigitSum sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps _ hSizeAux 𝓔 hinj radius9 hAbsBound hLogBound N₁ hN₁ v
  have key := hFirstBound w sc g (hE.mono (by omega)) Θ hSizeAux.theta_ge_hundred hThetaPowLeT ϖ R hOneLeWeight hWeightThetaPowLeR hSqBound
    (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (fun v => filterFamily (w := w) m v (gridLiftInt 𝓔 N)) (m : ℝ≥0) (PrimePowerApproximation.lowDigitSum sc 5) hle
    (errNonneg sc 5) hTLeWeight (sc.T)⁻¹ (inv_nonneg.mpr hTPos.le) (by rw [inv_mul_cancel₀ hTPos.ne']) hz hp
  refine Le.of_le2 key ?_
  push_cast at hFactorBound
  linarith

end ZetaTheory.Filter.SmallModulusShift
