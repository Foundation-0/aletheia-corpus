/- Reading edition
Proves controlled approximation between applying a chart lift to a stacked family and
stacking the coordinatewise chart lifts, with error scaling linearly in the number of
coordinates.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GenericFiberBinaryBoxAdditivity
import P.Zeta.C.ChartLiftStackAuxiliaryLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ChartLift2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate StackAux

variable {w : ZeroEstimates.Setup2}

theorem controlledApprox_lift_stack {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hRadiusLe7 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, StructuralData w (Γ' α)) {o : ℝ} (hz : ∀ v α, HasUniformBoundedApproximation (z v α) (R' / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R fun v => StructuralData.stack (z v)) (StructuralData.stack fun α => averagedStructuralData hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have hTRealPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := hCoeffBound15.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have hCoordNondegenerate : ∀ α, Uniform2 fun o => X o α := fun α =>
    nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ (nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (hCoordNondegenerate α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set scaledCoords : Fin k → σ → w.A.M.F := fun v α => LocalModels.normalizeTrunc R' (t • a v α) with hTruncDist
  have hScaledCoordsBound : ∀ v α, LocalModels.IsIntegerStep (scaledCoords v α) R' := fun v α => LocalModels.boundedBy_rounded_truncation R' _
  have hfix : ∀ v α, Invariant2 (fun o => X o α) (scaledCoords v α) := fun v α =>
    fixedByStabilizer_normalizeTrunc2 (fixedByStabilizer_smul2 ((z v α).fix _ (hCoordNondegenerate α)) t) R'
  set F : σ → w.A.M.F := fun α => (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) (fun v => scaledCoords v α) R' (fun v => hScaledCoordsBound v α)).supportFiltration.eval2 q with hF
  set leftData := truncatedChartData hν t R (fun v => StructuralData.stack (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, LocalModels.IsIntegerStep (((Finset.univ : Finset σ).toList.map (scaledCoords v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => isIntegerStep_foldr_box _ (hScaledCoordsBound v)
  set liftData := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (scaledCoords v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with hDataEq
  have hGEq7 : leftData.g = liftData.g := by rw [hDL, hDataEq]; rfl
  have hLeftZEq : ∀ v, leftData.z v = LocalModels.normalizeTrunc R (t • coneSum Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have hRightZEq : ∀ v, liftData.z v = coneSum Finset.univ (scaledCoords v) := fun v => by rw [hDataEq]; rfl
  have c1 : dist (leftData.supportFiltration.eval2 q) (liftData.supportFiltration.eval2 q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (LocalModels.dist_supportFiltration_eval_le leftData liftData hGEq7 q hPtNeZero).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [hLeftZEq, hRightZEq]
          have hCardMulRadiusLeR : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact hRadiusLe7
          have := dist_normalizeTrunc_finsetBoxSum_le (R := R) (R' := R') (Finset.univ : Finset σ) ht hCardMulRadiusLeR
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (liftData.supportFiltration.eval2 q) (coneSum Finset.univ F) ≤ 10 * k * n := by
    have := dist_genericFiber_foldr_box_le hν hCoeffBound15 hX hScaledCoordsBound hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (averagedStructuralData hν pt t R fun v => StructuralData.stack (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (leftData.supportFiltration.eval2 q).center2 := rfl
  have hY' : (StructuralData.stack fun α => averagedStructuralData hν pt t R' fun v => z v α).Y X =
      coneSum Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).center2 := rfl
  rw [hY, hY', ← smul_box_sum, ← centered_finsetBoxSum, AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hFiltrationBoxSum := Filtration2.dist_truncation_le hm (leftData.supportFiltration.eval2 q) (coneSum Finset.univ F)
  have hInvKTCast : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hInvKTCast]
  have hkTPos : (0 : ℝ) < k * t := mul_pos hKRealPos hTRealPos
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (hFiltrationBoxSum.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr hkTPos.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) hTRealPos.le
        linarith

end ZetaTheory.ChartLift2
