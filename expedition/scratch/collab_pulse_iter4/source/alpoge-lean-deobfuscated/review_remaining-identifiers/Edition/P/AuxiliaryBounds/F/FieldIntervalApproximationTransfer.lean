/- Reading edition
Establishes stability of modulus size conditions under interpolation and decreasing depth,
then transfers interval profile approximations with explicit bounds on size and error.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.ZeroEstimates.T.ThresholdApproximationOfIntervalBlocks
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
import P.AuxiliaryBounds.C.CutOutDistanceIntegralBounds
import P.AuxiliaryBounds.P.PrimePowerReductionCompatibility
import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
import P.AuxiliaryBounds.I.IntervalBlockApproxFormula
import P.AuxiliaryBounds.D.DecreasingProfileClosureLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.NodalReductionStatement

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Fourier2

theorem size_params_of_between (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : w.SizeParams ω S n (fun _ : Unit => q₀))
    (h₁ : w.SizeParams ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    w.SizeParams ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁))
    (by positivity)) (h₁ α).1, fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem size_params_of_depth_le (w : Setup2 L) {ω : PrimeWeights2} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n)
    (hq : w.SizeParams ω S n (fun _ : Unit => q)) : w.SizeParams ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨qWitness, affine_height_le_projection_add_const⟩ := hq α
  refine ⟨qWitness, fun P hP => le_trans ?_ (affine_height_le_projection_add_const P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

end Fourier2

set_option maxHeartbeats 800000 in
theorem Setup2.interval_approximation_transfer (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n n' j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hJLe13 : j ≤ n') {lo hi de e : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de)
    (hPrimeFactorsEq : de ≤ 1 / 10) (hScaledCubeLeS : 20 / de * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) / 4 ≤ S) (he : 0 ≤ e)
    (hOneLeE4 : e ≤ de / (50 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ))) {baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ}
    (hH : 0 < baseLeft ∧ baseLeft ≤ lo ∧ 8 * ((((4 * j + 2) ^ 3) : ℕ) : ℝ) * hi ≤ baseRight) (hU : 0 < upperLeft ∧ upperLeft ≤ lo ∧ upperRight = 2 * hi)
    (hL : 0 < lowerLeft ∧ lowerLeft < lL ∧ 2 * lo * (1 / lowerLeft - 1 / lL) = 1 ∧ 8 * hi ≤ lL)
    (hz : ∀ i, n' ≤ i → ∀ μ, thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ = 0 ∧ thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ = 0 ∧
      thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ = 0)
    {β : L ≃ₐ[ℚ] L} {q₁ q₀ q : ℕ} [NeZero q₁] [NeZero q₀] [NeZero q] (hq₁ : w.SizeParams ω S n' (fun _ : Unit => q₁))
    (hq₀ : w.SizeParams ω S n' (fun _ : Unit => q₀)) (hq : w.SizeParams ω S n (fun _ : Unit => q)) (hQ1Ge : (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 ≤ q₁)
    (hQLeQ0 : (q : ℝ) * S ^ 20 ≤ q₀) (hPrimeLeQ : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 20 ≤ q₀)
    {B e₀ : ℝ} (hB : 0 ≤ B) (hScaledBLeG : (4 + 40 / de) * B + 40 * S ^ 30 ≤ G) (he₀ : 0 ≤ e₀)
    (hErrSum2 : (4 + 40 / de) * e₀ + 40 / S ≤ 1)
    (hHasBound : w.Has2 ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hHasScaled2 : w.Has2 ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀)
    (hLr : w.Has2 ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3)) β (fun _ : Unit => q₁) B e₀) :
    w.Has2 ω S n (fun _ (_ : Unit) => glue2 j (Set.Ioc lo hi)) β (fun _ : Unit => q)
      ((4 + 40 / de) * B + 40 * S ^ 30) ((4 + 40 / de) * e₀ + 40 / S + Real.sqrt (3 * j * de)) := by
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hCubePos : (0 : ℝ) < (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlH : baseLeft ≤ baseRight := by nlinarith [hH.2.1, hH.2.2, hN1]
  have hLoLeHi : upperLeft ≤ upperRight := by linarith [hU.2.1, hU.2.2]
  have hHPoint := fun μ => PrimePowerApproximation.gain_le_one hH.1 hlH μ
  have hUPoint := fun μ => PrimePowerApproximation.gain_le_one hU.1 hLoLeHi μ
  have hMuEstimate := fun μ => PrimePowerApproximation.gain_le_one hL.1 hL.2.1.le μ
  have hSizeEstimate := sizeParams_log_bound hS1 (Setup2.SizeParams.toBase5 w hq₁)
  have hCubeDivLe : (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 ≤ S := by
    have : (1 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    nlinarith
  have hBoundU := isDecreasingProfile_iterateBound (PrimePowerApproximation.measurable_gain baseLeft baseRight) hHPoint he (fun i hi μ => (hz i hi μ).1)
  have sU := isDecreasingProfile_iterateBound (PrimePowerApproximation.measurable_gain upperLeft upperRight) hUPoint he (fun i hi μ => (hz i hi μ).2.1)
  have hBoundL := isDecreasingProfile_iterateBound (PrimePowerApproximation.measurable_gain lowerLeft lL) hMuEstimate he (fun i hi μ => (hz i hi μ).2.2)
  have hIterBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3)) :=
    profileParams_of_bounds hBoundU (fun i μ => (iterateBound_le_quarter hHPoint he _ i μ).trans hCubeDivLe) hS1 hSizeEstimate
  have hceil : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have hOneLeCeil : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := hS1.trans hceil
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have hQZeroPos : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hSPowLe : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 20 := pow_le_pow_left₀ hS0.le hceil 20
  have hQOneLower : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 ≤ q₁ := by
    push_cast
    calc (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * S ^ 20 ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 * (⌈S⌉₊ : ℝ) ^ 20 := by gcongr
      _ = (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 40 := by ring
      _ ≤ q₁ := hQ1Ge
  have hQZeroMulLe : (q₀ : ℝ) * S ^ 20 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by push_cast; gcongr
  have hProdPos : 0 < q₀ * ⌈S⌉₊ ^ 20 := by
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr hS0
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q₀)) (pow_pos this 20)
  haveI : NeZero (q₀ * ⌈S⌉₊ ^ 20) := ⟨hProdPos.ne'⟩
  have hScaledSizeParams : w.SizeParams ω S n' (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) := by
    refine Fourier2.size_params_of_between w hq₀ hq₁ ?_ ?_ hProdPos
    · exact_mod_cast (le_mul_of_one_le_right hQZeroPos.le hOneLeSPow).trans hQZeroMulLe
    · have := (le_mul_of_one_le_right (by positivity) hOneLeSPow).trans hQOneLower
      exact_mod_cast this
  have hB1 : B ≤ G := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [pow_pos hS0 30]
  have he1 : e₀ ≤ 1 := by
    have : (0 : ℝ) ≤ 40 / de := by positivity
    nlinarith [div_pos (by norm_num : (0:ℝ) < 40) hS0]
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have hToNNRealLe : ((ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ) ≤ S := by
    rw [Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)]
    exact (ThresholdIteration.iterateBound_le_quarter le_rfl le_rfl _ _).trans hCubeDivLe
  have h1 := Setup2.Has2.cut2 hreg hIterBound hσ hq₁ hScaledSizeParams (fun _ => hQOneLower) hToNNRealLe hB1 he1 hHasBound
  have hFourHundredLe : (400 : ℝ) ≤ 40 / de := by rw [le_div_iff₀ hde]; linarith
  have hCubeLeS : (((4 * j + 2) ^ 3 : ℕ) : ℝ) ≤ S := by
    have hFourLeDiv : (4 : ℝ) ≤ 20 / de := by rw [le_div_iff₀ hde]; linarith
    have h := mul_le_mul_of_nonneg_right hFourLeDiv (by positivity : (0 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have hInvSPos : (0 : ℝ) < 1 / S := by positivity
  have hSPowPos : (0 : ℝ) < S ^ 30 := by positivity
  have hDiffProp : IsDecreasingProfile n' (fun i μ => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    isDecreasingProfile_comp_monotone (a := thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3)) (F := fun x => x - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal) hBoundU
      (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have hDiffLe : ∀ i μ, ((thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) ≤
      thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ := fun i μ => by exact_mod_cast tsub_le_self
  have hDiffBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal) :=
    profileParams_of_bounds hDiffProp (fun i μ => (hDiffLe i μ).trans ((iterateBound_le_quarter hHPoint he _ i μ).trans hCubeDivLe)) hS1 hSizeEstimate
  have hDiffHas : w.Has2 ω S n' (fun _ (_ : Unit) i μ => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)
      β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) (B + 2 * S ^ 30) (e₀ + 2 / S) := h1
  have hSumLeG : 4 * B + 40 / de * B + 40 * S ^ 30 ≤ G := by
    have e1 : (4 + 40 / de) * B = 4 * B + 40 / de * B := by ring
    linarith
  have hSumLeOne : 4 * e₀ + 40 / de * e₀ + 40 / S ≤ 1 := by
    have e1 : (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ := by ring
    linarith
  have hBTermNonneg : 0 ≤ 40 / de * B := by positivity
  have hETermNonneg : 0 ≤ 40 / de * e₀ := by positivity
  have hFortyDiv : 40 / S = 40 * (1 / S) := by ring
  have hTwoDiv : 2 / S = 2 * (1 / S) := by ring
  have hPrimeBound : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) := by
    intro _ P hP
    push_cast
    have h := hPrimeLeQ P hP
    calc 8 * (P : ℝ) ^ n' * S ^ 40 = 8 * (P : ℝ) ^ n' * S ^ 20 * S ^ 20 := by ring
      _ ≤ (q₀ : ℝ) * (⌈S⌉₊ : ℝ) ^ 20 := mul_le_mul h hSPowLe (by positivity) hQZeroPos.le
  have hScaledProp : IsDecreasingProfile n' (fun i μ => 4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    isDecreasingProfile_comp_monotone (a := fun i μ => thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal) (F := fun x => 4 * x) hDiffProp
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero 4) (measurable_id.const_mul 4)
  have hScaledBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => 4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) :=
    profileParams_of_bounds hScaledProp (fun i μ => by
      have := (hDiffLe i μ).trans (iterateBound_le_quarter hHPoint he _ i μ)
      push_cast
      linarith) hS1 hSizeEstimate
  have h2 : w.Has2 ω S n' (fun _ (_ : Unit) i μ => 4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30)) (4 * (e₀ + 2 / S) + 1 / S) :=
    Setup2.Has2.smul hreg hDiffBound (c := 4) (by norm_num; linarith) hScaledBound hScaledSizeParams (by linarith) (by linarith)
      (by push_cast; linarith) hDiffHas
  have hMinProp : IsDecreasingProfile n' (fun i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    isDecreasingProfile_comp_monotone (a := fun i μ => 4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) (F := fun x => min x 1) hScaledProp
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) :=
    profileParams_of_bounds hMinProp (fun i μ => by
      have h : ((min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hSizeEstimate
  have h3 : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      (4 * (B + 2 * S ^ 30) + 2 * S ^ 30) (4 * (e₀ + 2 / S) + 1 / S + 2 / S) :=
    Setup2.Has2.meet2 hreg hScaledBound hσ hScaledSizeParams hPrimeBound (θ := 1) (by norm_num; linarith) (by linarith) (by linarith) h2
  have hρ : ((((20 / de).toNNReal : ℝ≥0)) : ℝ) = 20 / de := Real.coe_toNNReal _ (by positivity)
  have hDivLeS : 20 / de ≤ S := by
    have hOneLeCubeDiv : (1 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by
      have : (4 : ℝ) ≤ (((4 * j + 2) ^ 3 : ℕ) : ℝ) := by
        have : 4 ≤ (4 * j + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * j + 2) 3)
        exact_mod_cast this
      linarith
    have h := mul_le_mul_of_nonneg_left hOneLeCubeDiv (by positivity : (0 : ℝ) ≤ 20 / de)
    have e1 : 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
    linarith
  have hEHalf : 20 / de * e₀ = 40 / de * e₀ / 2 := by ring
  have hBHalf : 20 / de * B = 40 / de * B / 2 := by ring
  have hPrimeBoundQ1 : ∀ _ : Unit, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * S ^ 40 ≤ (q₁ : ℝ) := by
    intro u P hP
    have h := hPrimeBound u P hP
    have h' : ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) ≤ ((q₀ * ⌈S⌉₊ ^ 20 : ℕ) : ℝ) * S ^ 20 :=
      le_mul_of_one_le_right (by positivity) hOneLeSPow
    linarith
  have hIterU : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3)) :=
    profileParams_of_bounds sU (fun i μ => (iterateBound_le_quarter hUPoint he _ i μ).trans hCubeDivLe) hS1 hSizeEstimate
  have hScaledU : IsDecreasingProfile n' (fun i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) :=
    isDecreasingProfile_comp_monotone (a := thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) sU
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have hScaledUBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) :=
    profileParams_of_bounds hScaledU (fun i μ => by
      push_cast
      rw [hρ]
      have h := iterateBound_le_quarter hUPoint he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := hScaledCubeLeS) hS1 hSizeEstimate
  have hHasScaledIterate : w.Has2 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    Setup2.Has2.smul hreg hIterU (c := (20 / de).toNNReal) (by rw [hρ]; exact hDivLeS) hScaledUBound hq₁ hB1 he1 (by rw [hρ]; linarith) hHasScaled2
  have hMinUProp : IsDecreasingProfile n' (fun i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) :=
    isDecreasingProfile_comp_monotone (a := fun i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) hScaledU
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinUBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) :=
    profileParams_of_bounds hMinUProp (fun i μ => by
      have h : ((min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hSizeEstimate
  have hHasCappedIterate : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    Setup2.Has2.meet2 hreg hScaledUBound hσ hq₁ hPrimeBoundQ1 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hHasScaledIterate
  have hHasCappedScaledQ : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    Setup2.Has2.shrink_sizes hreg hMinUBound hσ hq₁ hScaledSizeParams (fun _ => hQOneLower) (by rw [hρ]; linarith) (by rw [hρ]; linarith) hHasCappedIterate
  have hIterL : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) => thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3)) :=
    profileParams_of_bounds hBoundL (fun i μ => (iterateBound_le_quarter hMuEstimate he _ i μ).trans hCubeDivLe) hS1 hSizeEstimate
  have hScaledL : IsDecreasingProfile n' (fun i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) :=
    isDecreasingProfile_comp_monotone (a := thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3)) (F := fun x => (20 / de).toNNReal * x) hBoundL
      (fun _ _ h => mul_le_mul_of_nonneg_left h zero_le) (mul_zero _) (measurable_id.const_mul _)
  have hScaledLBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) :=
    profileParams_of_bounds hScaledL (fun i μ => by
      push_cast
      rw [hρ]
      have h := iterateBound_le_quarter hMuEstimate he ((4 * j + 2) ^ 3) i μ
      calc 20 / de * ((thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) ≤ 20 / de * ((((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4) := by gcongr
        _ = 20 / de * (((4 * j + 2) ^ 3 : ℕ) : ℝ) / 4 := by ring
        _ ≤ S := hScaledCubeLeS) hS1 hSizeEstimate
  have hHasTightIterate : w.Has2 ω S n' (fun _ (_ : Unit) i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S) :=
    Setup2.Has2.smul hreg hIterL (c := (20 / de).toNNReal) (by rw [hρ]; exact hDivLeS) hScaledLBound hq₁ hB1 he1 (by rw [hρ]; linarith) hLr
  have hMinLProp : IsDecreasingProfile n' (fun i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    isDecreasingProfile_comp_monotone (a := fun i μ => (20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) (F := fun x => min x 1) hScaledL
      (fun _ _ h => min_le_min h le_rfl) (by simp) (measurable_id.min measurable_const)
  have hMinLBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    profileParams_of_bounds hMinLProp (fun i μ => by
      have h : ((min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
      linarith) hS1 hSizeEstimate
  have hHasCappedTightIterate : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₁)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S) :=
    Setup2.Has2.meet2 hreg hScaledLBound hσ hq₁ hPrimeBoundQ1 (θ := 1) (by norm_num; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hHasTightIterate
  have hHasTightScaledQ : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20)
      ((((20 / de).toNNReal : ℝ≥0) : ℝ) * B + 2 * S ^ 30 + 2 * S ^ 30) ((((20 / de).toNNReal : ℝ≥0) : ℝ) * e₀ + 1 / S + 2 / S + 2 / S) :=
    Setup2.Has2.shrink_sizes hreg hMinLBound hσ hq₁ hScaledSizeParams (fun _ => hQOneLower) (by rw [hρ]; linarith) (by rw [hρ]; linarith) hHasCappedTightIterate
  have hMinLeOne : ∀ i μ, ((min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hMinULeOne : ∀ i μ, ((min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hMinLLeOne : ∀ i μ, ((min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by exact_mod_cast min_le_right _ _
  have hSumProp : IsDecreasingProfile n' (fun i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) := isDecreasingProfile_add hMinProp hMinUProp
  have hMinBound3 : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) :=
    profileParams_of_bounds hSumProp (fun i μ => by rw [NNReal.coe_add]; linarith [hMinLeOne i μ, hMinULeOne i μ]) hS1 hSizeEstimate
  have hSumHas2 : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    Setup2.Has2.add hreg hMinBound hMinUBound hMinBound3 hScaledSizeParams (by linarith) (by rw [hρ]; linarith) (by linarith)
      (by rw [hρ]; linarith) h3 hHasCappedScaledQ
  have hSumProp2 : IsDecreasingProfile n' (fun i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) := isDecreasingProfile_add hSumProp hMinLProp
  have hMinBound2 : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) :=
    profileParams_of_bounds hSumProp2 (fun i μ => by rw [NNReal.coe_add, NNReal.coe_add]; linarith [hMinLeOne i μ, hMinULeOne i μ, hMinLLeOne i μ])
      hS1 hSizeEstimate
  have hSumHas : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) β (fun _ : Unit => q₀ * ⌈S⌉₊ ^ 20) _ _ :=
    Setup2.Has2.add hreg hMinBound3 hMinLBound hMinBound2 hScaledSizeParams (by rw [hρ]; linarith) (by rw [hρ]; linarith) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) hSumHas2 hHasTightScaledQ
  have hSumHas3 : w.Has2 ω S n' (fun _ (_ : Unit) i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) β (fun _ : Unit => q₀) _ _ :=
    Setup2.Has2.cut2 hreg hMinBound2 hσ hScaledSizeParams hq₀ (fun _ => hQZeroMulLe) (θ := 2) (by norm_num; linarith)
      (by rw [hρ]; linarith) (by rw [hρ]; linarith) hSumHas
  have hr : ∀ (γ : ℝ → ℝ) (i : ℕ) (μ : ℝ), ((thresholdProfile γ e ((4 * j + 2) ^ 3) i μ : ℝ≥0) : ℝ) = ThresholdIteration.thresholdIterate (γ μ) e ((4 * j + 2) ^ 3) i :=
    fun γ i μ => Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)
  have hw : (((ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal : ℝ≥0) : ℝ) = ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j := Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)
  have hb_eq : ∀ i μ, (((min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) = PrimePowerApproximation.intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ := by
    intro i μ
    rw [PrimePowerApproximation.intervalBlockApprox_eq j hde he]
    simp only [NNReal.coe_sub_def, NNReal.coe_add, NNReal.coe_min, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat,
      hρ, hr, hw]
  obtain ⟨hp1, -, -, hPartFour⟩ := PrimePowerApproximation.interval_block_approx_error_bound j hlo hlh hde hPrimeFactorsEq he hOneLeE4 hH hU hL
  have hbz : ∀ i μ, ¬ (i < j ∧ μ ∈ Set.Ioo lo hi) → (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) = 0 := by
    intro i μ h
    have h1 := (hp1 i μ).2
    rw [← hb_eq] at h1
    simp only [PrimePowerApproximation.matrixBlock, if_neg h] at h1
    exact NNReal.coe_eq_zero.mp (le_antisymm h1 (NNReal.coe_nonneg _))
  have hSumTermLe : ∀ i μ, (((min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2) : ℝ≥0) : ℝ) ≤ 1 := fun i μ => by
    rw [hb_eq]
    have h := (hp1 i μ).2
    simp only [PrimePowerApproximation.matrixBlock] at h
    split_ifs at h <;> linarith
  have hCombined := isDecreasingProfile_comp_monotone (a := fun i μ => min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1) (F := fun x => x - 2) hSumProp2
    (fun _ _ h => tsub_le_tsub_right h _) (zero_tsub _) (measurable_id.sub_const _)
  have hSumPropJ : IsDecreasingProfile j (fun i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) := by
    obtain ⟨hm, hMid, hd, -⟩ := hCombined
    exact ⟨hm, hMid, hd, fun i hi => funext fun μ => hbz i μ (fun h => absurd h.1 (by omega))⟩
  have hJLogLe : ∀ P ∈ ω.S, (j : ℝ) * Real.log P ≤ S := fun P hP =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJLe13) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
      (hSizeEstimate P hP)
  have hSumBound : HasUniformProfileBounds ω S n' (fun _ (_ : Unit) i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    profileParams_of_bounds hCombined (fun i μ => (hSumTermLe i μ).trans hS1) hS1 hSizeEstimate
  have hSumBoundJ : HasUniformProfileBounds ω S j (fun _ (_ : Unit) i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) :=
    profileParams_of_bounds hSumPropJ (fun i μ => (hSumTermLe i μ).trans hS1) hS1 hJLogLe
  have affine_height_le_projection_add_const : w.Has2 ω S j (fun _ (_ : Unit) i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q₀) _ _ := fun X hX =>
    Setup2.HasWeightedApprox.model_integral_pos hreg hJLe13 (shift_chain_of_integer_lifts w (β := β) hS1 hreg.2.1 hSumBound hq₀ hX) hSumBoundJ (hSumHas3 X hX)
  have hSumHasJ : w.Has2 ω S j (fun _ (_ : Unit) i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) β (fun _ : Unit => q) _ _ :=
    Setup2.Has2.shrink_sizes hreg hSumBoundJ hσ (Fourier2.size_params_of_depth_le w hJLe13 hq₀) (Fourier2.size_params_of_depth_le w hjn hq) (fun _ => hQLeQ0) (by rw [hρ]; linarith)
      (by rw [hρ]; linarith) affine_height_le_projection_add_const
  have hGlueProp : IsDecreasingProfile j (glue2 j (Set.Ioc lo hi)) := isDecreasingProfile_glue j lo hi
  have hGlueLeOne : ∀ i μ, ((glue2 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro i μ
    unfold glue2
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  have hGlueBound : HasUniformProfileBounds ω S j (fun _ (_ : Unit) => glue2 j (Set.Ioc lo hi)) :=
    profileParams_of_bounds hGlueProp (fun i μ => (hGlueLeOne i μ).trans hS1) hS1 hJLogLe
  have hConeSum : ∀ P ∈ ω.S, ∑ _α : Unit, Cone.logDistanceSq2 (P : ℕ) j (fun i μ => (min (4 * (thresholdProfile (PrimePowerApproximation.thresholdGain baseLeft baseRight) e ((4 * j + 2) ^ 3) i μ - (ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j).toNNReal)) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain upperLeft upperRight) e ((4 * j + 2) ^ 3) i μ) 1 + min ((20 / de).toNNReal * thresholdProfile (PrimePowerApproximation.thresholdGain lowerLeft lL) e ((4 * j + 2) ^ 3) i μ) 1 - 2)) (glue2 j (Set.Ioc lo hi)) ≤
      Real.sqrt (3 * j * de) ^ 2 := by
    intro P _
    rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
    refine (subspaceDistSq_le_integral_sum (P : ℕ) j hlo (hi := hi) (C := 1) (fun i => hSumPropJ.1 i) (fun i => hGlueProp.1 i)
      (fun i μ => ⟨hSumTermLe i μ, hGlueLeOne i μ⟩) (fun i μ h => ?_)).trans (le_trans (le_of_eq ?_) hPartFour)
    · rcases h with h | h
      · by_contra hμ
        exact h (hbz i μ (fun h' => hμ (Set.Ioo_subset_Icc_self h'.2)))
      · by_contra hμ
        apply h
        unfold glue2
        split_ifs
        · have : μ ∉ Set.Ioc lo hi := fun h' => hμ (Set.Ioc_subset_Icc_self h')
          simp [Set.indicator_apply, this]
        · rfl
    · refine Finset.sum_congr rfl fun i hi' => ?_
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(Set.countable_singleton hi).ae_notMem volume] with μ hμ _
      have hμ' : μ ≠ hi := hμ
      have hij : i < j := Finset.mem_range.mp hi'
      have hGlueEq : ((glue2 j (Set.Ioc lo hi) i μ : ℝ≥0) : ℝ) = PrimePowerApproximation.matrixBlock j lo hi i μ := by
        unfold glue2 PrimePowerApproximation.matrixBlock
        rw [if_pos hij]
        by_cases h : μ ∈ Set.Ioo lo hi
        · simp [Set.indicator_apply, Set.Ioo_subset_Ioc_self h, hij, h]
        · have : μ ∉ Set.Ioc lo hi := fun h2 => h ⟨h2.1, lt_of_le_of_ne h2.2 hμ'⟩
          simp [Set.indicator_apply, this, h]
      simp only [hb_eq, hGlueEq]
  intro X hX
  have hApprox := Setup2.HasWeightedApprox.weights_perturb hSumBoundJ hGlueBound (Real.sqrt_nonneg _) hConeSum (hSumHasJ X hX)
  have hRefine := Setup2.HasWeightedApprox.raise_order_of_vanishing hjn hGlueBound hApprox
  refine Setup2.HasWeightedApprox.mono hRefine ?_ ?_
  · rw [hρ]
    linarith [show (4 + 40 / de) * B = 4 * B + 40 / de * B by ring]
  · rw [hρ]
    linarith [show (4 + 40 / de) * e₀ = 4 * e₀ + 40 / de * e₀ by ring]

end ZeroEstimates.Field.Quantitative2
