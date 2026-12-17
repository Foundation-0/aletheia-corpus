/- Reading edition
Combines entropy bounds for rarely nonzero residues with a Gram difference estimate to
control approximation errors when integer lifts are additive with high probability.
-/

module
public import P.AuxiliaryBounds.M.ModularResidueCouplingBounds
public import P.AuxiliaryBounds.C.ConeGramEnergyAndShiftBounds
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem sqrt_entropy_le_of_rare_nonzero {m : ℕ} [NeZero m] {D : SampleDomain → ZMod m} (hD : Loc D) {τ₀ τ T : ℝ}
    (hpr : prob (fun ω => D ω ≠ 0) ≤ τ₀ + 2 * τ) (hTauZeroNonneg : 0 ≤ τ₀) (hTauBound7 : τ₀ ≤ 1 / 4) (hTauNonneg : 0 ≤ τ)
    (hτ : τ ≤ 1 / 100) (hm : Real.log m ≤ T) : √(H D) ≤ entropyScale (2 * τ₀ + 2 * τ) T := by
  unfold entropyScale
  apply Real.sqrt_le_sqrt
  have hF := entropy_le_fano_const hD (0 : ZMod m)
  rw [ZMod.card] at hF
  set t := prob fun ω => D ω ≠ 0 with ht
  have hTNonneg : 0 ≤ t := FiniteProbability.prob_nonneg _
  have hm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m))
  have hBinEntropyLe : Real.binEntropy t ≤ Real.binEntropy (2 * τ₀ + 2 * τ) := by
    by_cases h : 2 * τ₀ + 2 * τ ≤ 1 / 2
    · exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hTNonneg, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
    · rw [← Real.binEntropy_one_sub (2 * τ₀ + 2 * τ)]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hTNonneg, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩
        (by linarith)
  have hTLogMLe : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := by
    have h1 : t * Real.log m ≤ (2 * τ₀ + 2 * τ) * Real.log m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have h2 : (2 * τ₀ + 2 * τ) * Real.log m ≤ (2 * τ₀ + 2 * τ) * T := mul_le_mul_of_nonneg_left hm (by linarith)
    linarith
  linarith

theorem inner_sub_le_norm_mul_dist {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x x' y : X) :
    pairing2 x y - pairing2 x' y ≤ dist x x' * norm2 y := by
  have h := MetricCone2.inner_four_point_le x x' y 0
  rw [MetricCone2.inner_zero_right2, MetricCone2.inner_zero_right2] at h
  unfold norm2
  linarith

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.approximation_bound_of_lift_add_error {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q b)
    (frameData5 : w.VanishingWeights sc hU2 a) {Z X : SampleDomain → ZMod q} {U₀ : SampleDomain → ZMod hU2} (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X)
    {τ₀ : ℝ} (hTauZeroNonneg : 0 ≤ τ₀) (hTauBound7 : τ₀ ≤ 1 / 4) (hAddErrorLe : prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) ≤ τ₀)
    {hPrimeMem4 approxPoint5 wz : w.A.M.F} (hda : dist hPrimeMem4 (frameData5.Y U₀) ≤ sc.e)
    (hDistLe22 : dist wz (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) →
      dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 U₀) →
      dist (w.A.restrictValue P (frameData5.Y U₀)) (w.cone2 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.A.restrictValue P wz) (w.A.restrictValue P hPrimeMem4 ⊞₂ w.A.restrictValue P approxPoint5) ≤ sc.e)
    (h4 : dist (w.A.restrictValue P approxPoint5) (partitionValue (w.A.res P) Z) ≤ sc.e) :
    dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z)) ^ 2 ≤
      norm2 (J.Y X) ^ 2 + norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) ^ 2 - 2 * crossEnergy sc.n b a +
        2 * (sc.e * norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) +
          (7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * (norm2 (J.Y X) + sc.e)) := by
  obtain ⟨hZNondeg, hU, hZUIndep⟩ := nondegenerate_pair_iff.1 hZU
  have hLocZ : Loc Z := hZNondeg.1
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h7 := sc.ω.primeGe P hP
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hP).1
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPrimePowLeYPow : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPLeY _
  have hτ := sc.eps_pos
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPrimePowLeYPow
  obtain ⟨liftX, hLiftX⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
  have hLiftXApprox : IsApproximateReduction sc.τ liftX (lift2 X) := hLiftX.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  obtain ⟨coupledLift, hCoupledLiftApprox, hCoupledLiftIndep⟩ := exists_indep_coupling_le_error (m := (P : ℕ) ^ sc.n) hZU
  have hLiftUApprox : IsApproximateReduction sc.τ coupledLift (lift2 U₀) := hCoupledLiftApprox.mono (by
    have hq : (0 : ℝ) < hU2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hU2)
    rw [div_le_iff₀ hq]
    have := frameData5.hat
    nlinarith)
  set κ : ZMod q → ZMod ((P : ℕ) ^ sc.n) := fun c => ((c.val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) with hκ
  have hKappaDet : determinedBy (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have hShiftNondeg : Uniform2 fun ω => coupledLift ω + κ (Z ω) := (TowerApproximation.shift hLiftUApprox.1 hCoupledLiftIndep hKappaDet).1
  have hConeEstimate := w.dist_cones_add_partition_le_shift_entropy P h7 frameData5.toBoundedStep frameData5.le_one hLocZ κ hLiftUApprox.1 hCoupledLiftIndep hLiftXApprox.1 hShiftNondeg
  have hDiffLoc : Loc fun ω => coupledLift ω + κ (Z ω) - liftX ω :=
    FiniteProbability.loc_comp_binary (FiniteProbability.loc_comp_binary hLiftUApprox.1.1 hLocZ fun u z => u + κ z) hLiftXApprox.1.1 fun u v => u - v
  have hpr : prob (fun ω => coupledLift ω + κ (Z ω) - liftX ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : prob (fun ω => coupledLift ω + κ (Z ω) - liftX ω ≠ 0) ≤ prob (fun ω => coupledLift ω ≠ project2 _ (lift2 U₀) ω) +
        prob (fun ω => liftX ω ≠ project2 _ (lift2 X) ω ∨ lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) := by
      apply FiniteProbability.event_measure_le_add_of_imp_or
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1]
      simp only [project2, hκ, lift2] at hC ⊢
      rw [hC.2]
      push_cast
      ring
    have hC : prob (fun ω => liftX ω ≠ project2 _ (lift2 X) ω ∨ lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) ≤
        prob (fun ω => liftX ω ≠ project2 _ (lift2 X) ω) + prob (fun ω => lift2 X ω ≠ lift2 Z ω + lift2 U₀ ω) := by
      apply FiniteProbability.event_measure_le_add_of_imp_or
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [hLiftUApprox.2, hLiftXApprox.2]
  have hLogPowLe : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have hLogPLeY : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) hPLeY
    have := sc.depthBound2
    have hNNonneg : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tLe
    have he0 := sc.tPowInvPos
    have hT := sc.hundred_le_T
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEDivTLeOne (by norm_num)
    have hEDivTLe : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have hMainApp := sqrt_entropy_le_of_rare_nonzero hDiffLoc hpr hTauZeroNonneg hTauBound7 hτ.le hτ1 hLogPowLe
  set coneB := w.cone2 P sc.n b liftX
  set coneAWithZ := w.cone2 P sc.n a liftX ⊞₂ partitionValue (w.A.res P) Z
  have hG : crossEnergy sc.n b a ≤ pairing2 coneB coneAWithZ :=
    w.cross_energy_le_gram_cone_add_partition P h7 (by exact_mod_cast hlo) frameData5.toBoundedStep J.toBoundedStep frameData5.supp J.supp hLiftXApprox.1 hLocZ
  set u := w.A.restrictValue P (J.Y X)
  set v := w.A.restrictValue P (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z)
  have hu : dist u coneB ≤ sc.e := h1 liftX hLiftXApprox
  have hDistVOther : dist v coneAWithZ ≤ 7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.A.restrictValue P wz) ≤ 3 * sc.e := (w.reduceFiltration_dist_le P _ _).trans (by rw [dist_comm]; exact hDistLe22)
    have d2 : dist (w.A.restrictValue P hPrimeMem4) (w.cone2 P sc.n a coupledLift) ≤ 2 * sc.e := by
      have := (w.reduceFiltration_dist_le P hPrimeMem4 (frameData5.Y U₀)).trans hda
      have := h2 coupledLift hLiftUApprox
      linarith [dist_triangle (w.A.restrictValue P hPrimeMem4) (w.A.restrictValue P (frameData5.Y U₀)) (w.cone2 P sc.n a coupledLift)]
    have d3 : dist (w.A.restrictValue P hPrimeMem4 ⊞₂ w.A.restrictValue P approxPoint5) (w.cone2 P sc.n a coupledLift ⊞₂ partitionValue (w.A.res P) Z) ≤ 3 * sc.e := by
      have := MetricCone2.dist_box_eq_of_compatible (w.A.restrictValue P hPrimeMem4) (w.A.restrictValue P approxPoint5) (w.cone2 P sc.n a coupledLift) (partitionValue (w.A.res P) Z)
      linarith
    have hConeDistLe : dist (w.cone2 P sc.n a coupledLift ⊞₂ partitionValue (w.A.res P) Z) coneAWithZ ≤ 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      linarith
    linarith [dist_triangle v (w.A.restrictValue P wz) (w.A.restrictValue P hPrimeMem4 ⊞₂ w.A.restrictValue P approxPoint5),
      dist_triangle v (w.A.restrictValue P hPrimeMem4 ⊞₂ w.A.restrictValue P approxPoint5) (w.cone2 P sc.n a coupledLift ⊞₂ partitionValue (w.A.res P) Z),
      dist_triangle v (w.cone2 P sc.n a coupledLift ⊞₂ partitionValue (w.A.res P) Z) coneAWithZ]
  have hNormUEq : norm2 u = norm2 (J.Y X) := ArithmeticModel.norm_reduce P _
  have hNormVEq : norm2 v = norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) := ArithmeticModel.norm_reduce P _
  have hNormFinalLe : norm2 coneB ≤ norm2 (J.Y X) + sc.e := by
    have := dist_triangle coneB u 0
    unfold norm2 at hNormUEq ⊢
    rw [dist_comm] at hu
    linarith
  have hGramFinalU : pairing2 coneB v - pairing2 u v ≤ dist coneB u * norm2 v := inner_sub_le_norm_mul_dist coneB u v
  have hGramOtherV : pairing2 coneAWithZ coneB - pairing2 v coneB ≤ dist coneAWithZ v * norm2 coneB := inner_sub_le_norm_mul_dist coneAWithZ v coneB
  rw [MetricCone2.inner_comm coneAWithZ coneB, MetricCone2.inner_comm v coneB] at hGramOtherV
  have p1 : dist coneB u * norm2 v ≤ sc.e * norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.A.toEquivariantModel Z) := by
    rw [hNormVEq, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold norm2; exact dist_nonneg)
  have p2 : dist coneAWithZ v * norm2 coneB ≤ (7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * (norm2 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul hDistVOther hNormFinalLe (by unfold norm2; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := coneAWithZ)])
  have hd : dist u v ^ 2 = norm2 u ^ 2 + norm2 v ^ 2 - 2 * pairing2 u v := by unfold pairing2; ring
  rw [hd, hNormUEq, hNormVEq]
  linarith

end ZeroEstimates
