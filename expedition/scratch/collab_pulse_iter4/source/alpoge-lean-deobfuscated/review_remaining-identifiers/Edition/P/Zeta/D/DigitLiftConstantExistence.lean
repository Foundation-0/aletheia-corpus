/- Reading edition
Asserts the existence of a universal constant controlling the approximation obtained when
lifting digit encodings between injective grids, under scale, injectivity and nonempty
target hypotheses.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.S.ScaledFiltrationApproximation
public import P.Zeta.R.ReweightAlgebra
public import P.Zeta.D.DigitShiftWraparound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

set_option maxHeartbeats 800000 in
theorem exists_const_digit_lift_approx : ∃ C : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {κ m k N secondaryModulus N₁ : ℕ} [NeZero N]
    [NeZero secondaryModulus] [NeZero N₁] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {targetEquations : Finset (CoordIndex2 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl logTwoSteps : ℕ}
    {δ δ' o e S τ : ℝ}, PrimePowerApproximation.isAdmissible2 sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (gridLiftInt 𝓔 N) → Function.Injective (gridLiftInt targetEquations secondaryModulus) → targetEquations.Nonempty →
    (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (R / ϖ) o) →
    (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus)))) (R / ϖ) o) →
    (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (addLowerEncoding 𝓔 N targetEquations secondaryModulus) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))
      (TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus))) δ') →
    TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * secondaryModulus →
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex targetEquations secondaryModulus) 1) (R₀ / ϖ) o →
    TransferCertificate.ControlledApprox (simplexFamily (w := w) targetEquations secondaryModulus ϖ R) (TransferCertificate.reweight (5 * k : ℝ≥0) id (truncatedSimplexFamily targetEquations secondaryModulus ϖ R)) o →
    ∀ ζ : ∀ α : CoordIndex2 κ k, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    Le (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁)) (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R)
      (StructuralData.smul (5 * k : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)) δ →
    Le (translate5 (k := k) 𝓔 N (N₁ := N₁)) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0)) (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * hKBound6 τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N secondaryModulus N₁ _ _ _ 𝓔 targetEquations ϖ R R₀ i₀ kl logTwoSteps δ δ' o e S τ hT hkm hϖ hScaleBound hS hinj hTargetDist hpowNeZero hPointLower hPointUpper
    hPointBound hOneLePairDegree hδ he hle hM hTauNonneg hτ1 hτ hF hApprox4 ζ hζ hsup
  have hVarpiPos : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) hScaleBound
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (addLowerEncoding 𝓔 N targetEquations secondaryModulus)
      (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N)))
      (StructuralData.smul (nodeWeight (nodeChoices i)) (TransferCertificate.reweight (gapWeight m k (nodeChoices i)) id
        (filterFamily (w := w) k (nodeChoices i) (gridLiftInt targetEquations secondaryModulus)))) (4 * δ') := by
    intro i
    refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (hle _) _) ?_
    have hc : ((nodeWeight (nodeChoices i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [nodeWeight, nodeChoices] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc hOneLePairDegree
  have h1 : Le (addLowerEncoding 𝓔 N targetEquations secondaryModulus) (simplexFamily (w := w) 𝓔 N ϖ R)
      (combineNodes ϖ R fun v => TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    TransferCertificate.le_smul (TransferCertificate.saturated_le_of_le three_injective hCert (by norm_num) hϖ hL (fun i => hPointLower _) (fun i => hPointUpper _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → StructuralData w (weightedSimplex targetEquations secondaryModulus) := fun i =>
    StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) k (nodeChoices i) (gridLiftInt targetEquations secondaryModulus)) with hz
  have hSmulEq : ∀ i, StructuralData.smul (nodeWeight (nodeChoices i)) (TransferCertificate.reweight (gapWeight m k (nodeChoices i)) id
      (filterFamily (w := w) k (nodeChoices i) (gridLiftInt targetEquations secondaryModulus))) = TransferCertificate.reweight (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [ReweightAlgebra.smul_reweight]
    congr 1
    fin_cases i <;> simp [hρ, nodeWeight, gapWeight, nodeChoices]
  have hN1 := ZetaTheory.GradedFlag.scaled_gradedFamily_estimate three_injective hCert (by norm_num) hϖ ρ z (fun i => hPointBound _)
    (fun i => by rw [← hSmulEq i]; exact hPointUpper _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSLe : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have hBoxEq : (combineNodes ϖ R fun v => TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus))) =
      StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => TransferCertificate.reweight (ρ i : ℝ≥0) id (z i)) := by
    show StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i))
      (TransferCertificate.reweight (gapWeight m k (nodeChoices i)) id (filterFamily (w := w) k (nodeChoices i) (gridLiftInt targetEquations secondaryModulus)))) = _
    simp only [hSmulEq]
  have hModelEq : simplexFamily (w := w) targetEquations secondaryModulus ϖ R = StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R z) := rfl
  have hScaledSum : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : TransferCertificate.ControlledApprox (combineNodes ϖ R fun v => TransferCertificate.reweight (gapWeight m k v) id (filterFamily (w := w) k v (gridLiftInt targetEquations secondaryModulus)))
      (TransferCertificate.reweight ((6 * (m - k) : ℕ) : ℝ≥0) id (simplexFamily (w := w) targetEquations secondaryModulus ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := TransferCertificate.ControlledApprox.smul 3 hN1
    rw [ReweightAlgebra.smul_reweight, hScaledSum, ← hBoxEq, ← hModelEq] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, hDEq⟩ := hd
  have hMSubK : m - k = d := by omega
  have h3 : TransferCertificate.ControlledApprox (TransferCertificate.reweight ((6 * (m - k) : ℕ) : ℝ≥0) id (simplexFamily (w := w) targetEquations secondaryModulus ϖ R))
      (TransferCertificate.reweight ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R)) o := by
    have := TransferCertificate.ControlledApprox.reweight ((6 * (m - k) : ℕ) : ℝ≥0) id hApprox4
    rw [ReweightAlgebra.reweight_reweight] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [hMSubK, hDEq]
      push_cast
      ring
    rw [hc] at this
    exact this
  have hFiveMPos : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) hkm
    positivity
  have hMonoStep := ReweightAlgebra.cut_reweight_controlled (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) hFiveMPos le_self_add
    (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R)
  rw [add_tsub_cancel_left] at hMonoStep
  have hTransfer := ReweightAlgebra.controlled_trans
    (TransferCertificate.ControlledApprox.cutOutInWeight (5 * m : ℝ≥0) (ReweightAlgebra.controlled_trans h2 h3)) hMonoStep
  have h4 : Le (addLowerEncoding 𝓔 N targetEquations secondaryModulus) (truncatedSimplexFamily (w := w) 𝓔 N ϖ R)
      (TransferCertificate.reweight ((m - k : ℕ) : ℝ≥0) id (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    TransferCertificate.le_of_close_right (TransferCertificate.le_smoothing h1 (5 * m : ℝ≥0)) hTransfer
  have hp : Le (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁)) (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0) : StructuralData w (weightedSimplex targetEquations secondaryModulus))
      (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0) : StructuralData w (CoordIndex2 κ k → ZMod N₁)) 0 := by
    have := TransferCertificate.le_reweight_zero hsup.1 ((m - k : ℕ) : ℝ≥0) (id : weightedSimplex targetEquations secondaryModulus → weightedSimplex targetEquations secondaryModulus)
      (id : (CoordIndex2 κ k → ZMod N₁) → (CoordIndex2 κ k → ZMod N₁)) (fun d a => residualShiftAct a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← ReweightAlgebra.normFamily_eq_reweight_top, ← ReweightAlgebra.normFamily_eq_reweight_top] at this
    exact this
  have h5 : Le (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁)) (TransferCertificate.reweight ((m - k : ℕ) : ℝ≥0) id (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R))
      (TransferCertificate.add (StructuralData.scaledPartitionFamily ((m - k : ℕ) : ℝ≥0))
        (StructuralData.smul ((4 * m + k : ℕ) : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))) (0 + δ) := by
    have := TransferCertificate.le_add_right2 (TransferCertificate.add_le_two_pow hp hsup)
      (StructuralData.smul ((4 * (m - k) : ℕ) : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
    rw [ReweightAlgebra.add_smul_add_smul,
      ← ReweightAlgebra.reweight_id_eq_add ((m - k : ℕ) : ℝ≥0) (truncatedSimplexFamily (w := w) targetEquations secondaryModulus ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [hMSubK, hDEq]
      push_cast
      ring
    rw [hc] at this
    exact this
  have hBijective : ∀ D : CoordIndex2 κ k → ZMod N₁, Function.Bijective fun a : weightedSimplex 𝓔 N => translate5 (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (extendByZero15 k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have hFstEq := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [translate5] at hFstEq h2'
      exact Prod.ext hFstEq (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [translate5]
  haveI : Nonempty (weightedSimplex targetEquations secondaryModulus) := ⟨(⟨hpowNeZero.choose, hpowNeZero.choose_spec⟩, 0)⟩
  have hw := DigitShiftWraparound.card_digitShift_mismatch_le (N := N) (N₁ := N₁) 𝓔 targetEquations hτ
  have hchain := TransferCertificate.le_compose_of_mostly_eq h4 h5 hBijective hTauNonneg hτ1 (by convert hw) hM
  refine TransferCertificate.le_mono_error2 hchain ?_
  have hHundredSplit : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have hScaleLe : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left hScaleBound (by linarith)
  have hSOMul : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right hSLe ho.le
  rw [hHundredSplit]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [hScaleLe, hSOMul, hScaleBound, ho, hs0, hδ, hOneLePairDegree, he]

end ZetaTheory.BlockIndex3
