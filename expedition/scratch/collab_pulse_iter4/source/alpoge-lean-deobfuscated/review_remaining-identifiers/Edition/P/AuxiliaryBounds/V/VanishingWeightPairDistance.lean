/- Reading edition
Bounds squared distances of combined filtrations under vanishing weights when sums of
residue maps mostly agree, with errors involving e, τ and the mismatch density τ0.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits
public import P.AuxiliaryBounds.E.EntropyBoundsForApproximateLiftAddition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

theorem approximation_bound_of_lift_add_error {β : L ≃ₐ[ℚ] L} {q hU2 : ℕ} [NeZero q] [NeZero hU2] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q b) (frameData5 : w.VanishingWeights sc β hU2 a) {Z X : SampleDomain → ResidueVector w.D q} {U₀ : SampleDomain → ResidueVector w.D hU2}
    (hZU : Uniform2 (pair2 Z U₀)) (hX : Uniform2 X) {τ₀ : ℝ} (hTauZeroNonneg : 0 ≤ τ₀) (hTauBound7 : τ₀ ≤ 1 / 4)
    (hAddErrorLe : prob (fun ω => w.galoisIntegerLift β X ω ≠ w.galoisIntegerLift β Z ω + w.galoisIntegerLift β U₀ ω) ≤ τ₀)
    {hPrimeMem4 approxPoint5 wz : w.W.M.F} (hda : dist hPrimeMem4 (frameData5.Y U₀) ≤ sc.e)
    (hDistLe22 : dist wz (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) ≤ 3 * sc.e) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (h1 : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n b E) ≤ sc.e)
    (h2 : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β U₀) →
      dist (w.reduce2 P (frameData5.Y U₀)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e)
    (h3 : dist (w.reduce2 P wz) (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5) ≤ sc.e)
    (h4 : dist (w.reduce2 P approxPoint5) (partitionValue (w.A.res P) Z) ≤ sc.e) :
    dist (w.reduce2 P (J.Y X)) (w.reduce2 P (frameData5.Y U₀ ⊞₂ partitionValue w.W Z)) ^ 2 ≤
      norm2 (J.Y X) ^ 2 + norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) ^ 2 - 2 * crossEnergy sc.n b a +
        2 * (sc.e * norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) +
          (7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * (norm2 (J.Y X) + sc.e)) := by
  obtain ⟨hZNondeg, hU, hZUIndep⟩ := nondegenerate_pair_iff.1 hZU
  have hZLoc : Loc Z := hZNondeg.1
  have hSp : P ∈ w.SubFamily := J.supported4 hP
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
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hrd : ∀ a, w.primePowerReduction P sc.n a = w.reduction_exists P hSp sc.n a := fun a => w.prime_power_reduction_eq_of_mem hSp sc.n a
  obtain ⟨baseLift, hBaseSpec⟩ := w.exists_nondegenerate_mod_approx2 hSp (n := sc.n) (β := β) hX
  have hBaseMono : w.nearResidues P sc.n sc.τ baseLift (w.galoisIntegerLift β X) := hBaseSpec.mono (by
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ hq]
    have := J.hat
    nlinarith)
  have hρ : ∃ j, IsUnit (w.reduction_exists P hSp sc.n (w.galoisConjugateBasis β j)) := by
    obtain ⟨j, hj⟩ := w.exists_is_unit_basis_image hSp β sc.n
    exact ⟨j, by rwa [hrd] at hj⟩
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have := sc.tLe
    have he0 := sc.tPowInvPos
    have hT := sc.hundred_le_T
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2' : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEDivTLeOne (by norm_num)
    have hEDivTLe : sc.e / sc.T ≤ sc.e := div_le_self he0.le (by linarith)
    linarith
  have hUPos : (0 : ℝ) < hU2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hU2)
  have hPowLeTauU : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * hU2 := by
    have := frameData5.hat
    nlinarith
  have hPowLeU : (P : ℕ) ^ sc.n ≤ hU2 := by
    have hTauLeOne : sc.τ ≤ 1 := by linarith
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ hU2 := by nlinarith
    exact_mod_cast this
  obtain ⟨weightedDegree, hFieldEstimate, hLiftAux, hFieldConclusion⟩ :=
    ZeroEstimates.Field.exists_residue_approx_indep (w.galoisConjugateBasis β) (w.reduction_exists P hSp sc.n) hρ hU hZLoc hZUIndep.symm hPowLeU
  have hWeightSpec : w.nearResidues P sc.n sc.τ weightedDegree (w.galoisIntegerLift β U₀) := by
    refine ⟨hFieldEstimate, ?_⟩
    simp only [hrd]
    refine hFieldConclusion.trans ?_
    rw [div_le_iff₀ hUPos]
    exact hPowLeTauU
  set κ : ResidueVector w.D q → ZMod ((P : ℕ) ^ sc.n) := fun c => w.primePowerReduction P sc.n (lift2 (w.galoisConjugateBasis β) c) with hκ
  have hKappaDet : determinedBy (fun ω => κ (Z ω)) Z := fun ω ω' h => by simp only [h]
  have hShiftNondeg : Uniform2 fun ω => weightedDegree ω + κ (Z ω) := (TowerApproximation.shift hWeightSpec.1 hLiftAux hKappaDet).1
  have hReprApp := w.toBase5.dist_cones_add_partition_le_shift_entropy P h7 frameData5.toBoundedStep frameData5.le_one hZLoc κ hWeightSpec.1 hLiftAux hBaseMono.1 hShiftNondeg
  have hDiffLoc : Loc fun ω => weightedDegree ω + κ (Z ω) - baseLift ω :=
    FiniteProbability.loc_comp_binary (FiniteProbability.loc_comp_binary hWeightSpec.1.1 hZLoc fun u z => u + κ z) hBaseMono.1.1 fun u v => u - v
  have hpr : prob (fun ω => weightedDegree ω + κ (Z ω) - baseLift ω ≠ 0) ≤ τ₀ + 2 * sc.τ := by
    have hA : prob (fun ω => weightedDegree ω + κ (Z ω) - baseLift ω ≠ 0) ≤ prob (fun ω => weightedDegree ω ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β U₀ ω)) +
        prob (fun ω => baseLift ω ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β X ω) ∨ w.galoisIntegerLift β X ω ≠ w.galoisIntegerLift β Z ω + w.galoisIntegerLift β U₀ ω) := by
      apply FiniteProbability.event_measure_le_add_of_imp_or
      intro ω hB hC
      push Not at hB hC ⊢
      rw [hB, hC.1, hC.2, map_add]
      simp only [hκ, Setup2.galoisIntegerLift]
      abel
    have hC : prob (fun ω => baseLift ω ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β X ω) ∨ w.galoisIntegerLift β X ω ≠ w.galoisIntegerLift β Z ω + w.galoisIntegerLift β U₀ ω) ≤
        prob (fun ω => baseLift ω ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β X ω)) + prob (fun ω => w.galoisIntegerLift β X ω ≠ w.galoisIntegerLift β Z ω + w.galoisIntegerLift β U₀ ω) := by
      apply FiniteProbability.event_measure_le_add_of_imp_or
      intro ω hB hC' h
      rcases h with h | h
      · exact hB h
      · exact hC' h
    linarith [hWeightSpec.2, hBaseMono.2]
  have hLogPowLe : Real.log (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    rw [Real.log_pow]
    have hLogPLeY : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by exact_mod_cast P.2.pos) hPLeY
    have := sc.depthBound2
    have hNNonneg : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hMainApp := sqrt_entropy_le_of_rare_nonzero hDiffLoc hpr hTauZeroNonneg hTauBound7 hτ.le hτ1 hLogPowLe
  set coneB : (w.A.res P).M.F := w.toBase5.cone2 P sc.n b baseLift
  set coneSum : (w.A.res P).M.F := w.toBase5.cone2 P sc.n a baseLift ⊞₂ partitionValue (w.A.res P) Z
  set coneA : (w.A.res P).M.F := w.toBase5.cone2 P sc.n a weightedDegree
  have hG : crossEnergy sc.n b a ≤ pairing2 coneB coneSum :=
    w.toBase5.cross_energy_le_gram_cone_add_partition P h7 (by exact_mod_cast hlo) frameData5.toBoundedStep J.toBoundedStep frameData5.supp J.supp hBaseMono.1 hZLoc
  set u := w.reduce2 P (J.Y X)
  set v := w.reduce2 P (frameData5.Y U₀ ⊞₂ partitionValue w.W Z)
  have hu : dist u coneB ≤ sc.e := h1 baseLift hBaseMono
  have hDistVOther : dist v coneSum ≤ 7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have d1 : dist v (w.reduce2 P wz) ≤ 3 * sc.e := (w.dist_reduceAt_le P _ _).trans (by rw [dist_comm]; exact hDistLe22)
    have d2 : dist (w.reduce2 P hPrimeMem4) (coneA) ≤ 2 * sc.e := by
      have := (w.dist_reduceAt_le P hPrimeMem4 (frameData5.Y U₀)).trans hda
      have := h2 weightedDegree hWeightSpec
      linarith [dist_triangle (w.reduce2 P hPrimeMem4) (w.reduce2 P (frameData5.Y U₀)) (coneA)]
    have d3 : dist (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5) (coneA ⊞₂ partitionValue (w.A.res P) Z) ≤ 3 * sc.e := by
      have := MetricCone2.dist_box_eq_of_compatible (w.reduce2 P hPrimeMem4) (w.reduce2 P approxPoint5) (coneA) (partitionValue (w.A.res P) Z)
      linarith
    have hDistSumOther : dist (coneA ⊞₂ partitionValue (w.A.res P) Z) coneSum ≤ 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T :=
      hReprApp.trans (by linarith [hMainApp])
    have t1 := dist_triangle v (w.reduce2 P wz) (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5)
    have t2 := dist_triangle v (w.reduce2 P hPrimeMem4 ⊞₂ w.reduce2 P approxPoint5) (coneA ⊞₂ partitionValue (w.A.res P) Z)
    have hTriangle : dist v coneSum ≤ dist v (coneA ⊞₂ partitionValue (w.A.res P) Z) +
        dist (coneA ⊞₂ partitionValue (w.A.res P) Z) coneSum := dist_triangle _ _ _
    linarith
  have hNormUEq : norm2 u = norm2 (J.Y X) := (w.reduceAt_firstMoment_and_norm hSp _).2
  have hNormVEq : norm2 v = norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) := (w.reduceAt_firstMoment_and_norm hSp _).2
  have hNormFinalLe : norm2 coneB ≤ norm2 (J.Y X) + sc.e := by
    have := dist_triangle coneB u 0
    unfold norm2 at hNormUEq ⊢
    rw [dist_comm] at hu
    linarith
  have hGramFinalU : pairing2 coneB v - pairing2 u v ≤ dist coneB u * norm2 v := inner_sub_le_norm_mul_dist coneB u v
  have hGramOtherV : pairing2 coneSum coneB - pairing2 v coneB ≤ dist coneSum v * norm2 coneB := inner_sub_le_norm_mul_dist coneSum v coneB
  rw [MetricCone2.inner_comm coneSum coneB, MetricCone2.inner_comm v coneB] at hGramOtherV
  have p1 : dist coneB u * norm2 v ≤ sc.e * norm2 (frameData5.Y U₀ ⊞₂ partitionValue w.W Z) := by
    rw [hNormVEq, dist_comm]
    exact mul_le_mul_of_nonneg_right hu (by unfold norm2; exact dist_nonneg)
  have p2 : dist coneSum v * norm2 coneB ≤ (7 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T) * (norm2 (J.Y X) + sc.e) := by
    rw [dist_comm]
    exact mul_le_mul hDistVOther hNormFinalLe (by unfold norm2; exact dist_nonneg) (by linarith [dist_nonneg (x := v) (y := coneSum)])
  have hd : dist u v ^ 2 = norm2 u ^ 2 + norm2 v ^ 2 - 2 * pairing2 u v := by unfold pairing2; ring
  rw [hd, hNormUEq, hNormVEq]
  linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
