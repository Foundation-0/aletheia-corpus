/- Reading edition
Proves monotonicity facts for incremented exponents and profile weights, transports stage
expansions along equal parameters, and iterates truncation and scaling steps across a list
of indices.
-/

module
public import P.Zeta.I.IteratedWittExponentTransfers
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 dOffset radiusOffset oOffset epsilonOffset uOffset deltaOffset uMargin deltaMargin : ℝ}

theorem le_foldl_incrementAt (L : List ℕ) (e : ℕ → ℕ) (s : ℕ) : e s ≤ L.foldl incrementAt e s := by
  induction L generalizing e with
  | nil => exact le_rfl
  | cons S L ih =>
    refine le_trans ?_ (ih (incrementAt e S))
    simp only [incrementAt, Function.update_apply]
    split_ifs with hs
    · subst hs; omega
    · exact le_rfl

omit [DecidableEq Λ] in
theorem profileWeight_nonneg (hη : 0 ≤ η) (s : ℕ) : 0 ≤ shiftedWeightSum η m f s := by
  unfold shiftedWeightSum WeightSystem.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
  nlinarith

omit [DecidableEq Λ] in
theorem profileWeight_mono (hη : 0 ≤ η) {s s' : ℕ} (hs : s ≤ s') : shiftedWeightSum η m f s ≤ shiftedWeightSum η m f s' := by
  unfold shiftedWeightSum WeightSystem.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))
  unfold WeightSystem.indicatorBelow
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (by omega)).elim
  · simp
  · exact le_rfl

theorem scaledStage_congr {e₀ e e' : ℕ → ℕ} {A₀ A A' : ℝ≥0} {D₀ R₀ baseOffset3 ε₀ D R o ε D' R' o' ε' Uc U U' : ℝ}
    {g g' : ℝ → ℝ} (st : ScaledStageExpansion w sc h η m f e₀ A₀ D₀ R₀ baseOffset3 ε₀)
    (H : ∃ st' : ScaledStageExpansion w sc h η m f e A D R o ε, ∀ δ : ℝ,
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A₀ (shiftedWeightSystem m f))) st.y lo Uc δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st'.y lo U (g δ))
    (he : e = e') (hA : A = A') (hD : D ≤ D') (hR : R = R') (ho : o = o') (hε : ε = ε') (hU : U' ≤ U)
    (hg : ∀ δ, g δ = g' δ) :
    ∃ st' : ScaledStageExpansion w sc h η m f e' A' D' R' o' ε', ∀ δ : ℝ,
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A₀ (shiftedWeightSystem m f))) st.y lo Uc δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A' (shiftedWeightSystem m f))) st'.y lo U' (g' δ) := by
  subst he hA hR ho hε
  obtain ⟨st', hst'⟩ := H
  refine ⟨{ st' with rat := pathApprox_mono st'.rat le_rfl hD le_rfl }, fun δ hδ => ?_⟩
  rw [← hg δ]
  intro Q _ hQ hLogBound28 J
  exact hst' δ hδ Q hQ (fun α => ⟨(hLogBound28 α).1, (hLogBound28 α).2.trans hU⟩) J

theorem iterate_truncation_scaling (hParams10 : AdjacentTransferCondition w sc h η m f θ Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 uMargin)
    (hRestriction4 : ZeroExponentResetCondition w sc h η m f lo2 hiLevel lo U dBound radiusBound3 offsetBound2 dOffset radiusOffset oOffset epsilonOffset uOffset deltaOffset deltaMargin)
    (hh : 0 ≤ h) (hη : 0 < η) {G : ℕ} (hG : 2 * Hn * J ≤ (2 : ℝ) ^ G) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {L : List ℕ} (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m)
    (hV : GapAdmissibleSchedule G e L)
    (hRange15 : ∀ α ≤ m, lo2 + 1 ≤ e α ∧ ((L.foldl incrementAt e α : ℕ) : ℝ) + 2 ≤ hiLevel) {A : ℝ≥0}
    (hA : 1 / 2 + 2 * L.sum * (θ : ℝ) ≤ A) (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((L.foldl incrementAt e s : ℕ) - e s : ℝ) +
        shiftedWeightSum η m f m) + L.sum * stepCost + L.length * dOffset ≤ dBound)
    (hR : R + L.sum * radiusStep + L.length * radiusOffset ≤ radiusBound3) (hErrorNonneg18 : 0 ≤ o) (ho : o + L.sum * kStep + L.length * oOffset ≤ offsetBound2)
    (hε0 : 0 ≤ ε) (hε : ε + L.sum * epsilonStep + L.length * epsilonOffset ≤ epsilonBound) (hStepCost : 0 ≤ stepCost) (hPairOffsetNonneg : 0 ≤ dOffset)
    (hNonneg36 : 0 ≤ kStep) (hLower11 : 0 ≤ oOffset) (hEpsilonStepNonneg : 0 ≤ epsilonStep) (hEpsilonOffsetNonneg : 0 ≤ epsilonOffset) (hKr : 0 ≤ radiusStep) (hRadiusOffsetNonneg : 0 ≤ radiusOffset)
    (hUc : Uc ≤ U) (hU : hiLevel * Real.log 2 + uMargin + deltaMargin + (L.sum * uStep + L.length * uOffset) ≤ Uc) (hKu : 0 ≤ uStep)
    (hUOffsetNonneg : 0 ≤ uOffset) (hVRateNonneg : 0 ≤ uMargin) (hVOffsetNonneg : 0 ≤ deltaMargin) (st : ScaledStageExpansion w sc h η m f e A D R o ε) :
    ∃ st' : ScaledStageExpansion w sc h η m f (L.foldl incrementAt e) (A - 2 * L.sum * θ)
        (D + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((L.foldl incrementAt e s : ℕ) - e s : ℝ) +
          L.sum * stepCost + L.length * dOffset)
        (R + L.sum * radiusStep + L.length * radiusOffset) (o + L.sum * kStep + L.length * oOffset) (ε + L.sum * epsilonStep + L.length * epsilonOffset),
      ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st.y lo Uc δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 (A - 2 * L.sum * θ) (shiftedWeightSystem m f))) st'.y lo
          (Uc - (L.sum * uStep + L.length * uOffset)) (δ + L.sum * hDeltaMul2 + L.length * deltaOffset) := by
  have hLogBound28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hW : ∀ s, 0 ≤ h * shiftedWeightSum η m f s := fun s => mul_nonneg hh (profileWeight_nonneg hη.le s)
  induction L generalizing e A D R o ε Uc with
  | nil =>
    refine scaledStage_congr (g := fun δ => δ) st ⟨st, fun δ hδ => hδ⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · intro δ; simp
  | cons S L ih =>
    have hS := hL S List.mem_cons_self
    have hTailBounds : ∀ S' ∈ L, 1 ≤ S' ∧ S' ≤ m := fun S' hS' => hL S' (List.mem_cons_of_mem S hS')
    obtain ⟨hg, hV'⟩ := hV
    have hsum : (((S :: L).sum : ℕ) : ℝ) = S + L.sum := by simp
    have hlen : (((S :: L).length : ℕ) : ℝ) = L.length + 1 := by simp
    have hc : ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((incrementAt e S s : ℕ) - e s : ℝ) = shiftedWeightSum η m f S := by
      rw [Finset.sum_eq_single S]
      · simp [incrementAt]
      · intro b _ hb
        simp [incrementAt, Function.update_of_ne hb]
      · intro hmem
        exact absurd (Finset.mem_range.2 (by omega)) hmem
    have hsplit : ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * (((S :: L).foldl incrementAt e s : ℕ) - e s : ℝ) =
        shiftedWeightSum η m f S + ∑ s ∈ Finset.range (m + 1),
          shiftedWeightSum η m f s * ((L.foldl incrementAt (incrementAt e S) s : ℕ) - incrementAt e S s : ℝ) := by
      rw [List.foldl_cons, ← hc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hT : 0 ≤ ∑ s ∈ Finset.range (m + 1),
        shiftedWeightSum η m f s * ((L.foldl incrementAt (incrementAt e S) s : ℕ) - incrementAt e S s : ℝ) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (profileWeight_nonneg hη.le s) (sub_nonneg.2 ?_)
      exact_mod_cast le_foldl_incrementAt L (incrementAt e S) s
    have hLogProductNonneg := mul_nonneg (mul_nonneg hh hLogBound28) hT
    have hmono : h * shiftedWeightSum η m f S * Real.log 2 ≤ h * shiftedWeightSum η m f m * Real.log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (profileWeight_mono hη.le hS.2) hh) hLogBound28
    have hWeightedSumNonneg := mul_nonneg (mul_nonneg hh hLogBound28) (add_nonneg hT (profileWeight_nonneg (m := m) (f := f) hη.le m))
    rw [hsplit] at hD
    rw [hsum, hlen] at hD hR ho hε hU
    rw [hsum] at hA
    have hListSumNonneg : (0 : ℝ) ≤ L.sum := by positivity
    have hLengthNonneg : (0 : ℝ) ≤ L.length := by positivity
    have hS0 : (0 : ℝ) ≤ S := by positivity
    have hθ : (0 : ℝ) ≤ θ := θ.2
    have h1 := mul_nonneg hListSumNonneg hStepCost
    have h2 := mul_nonneg hLengthNonneg hPairOffsetNonneg
    have h3 := mul_nonneg hListSumNonneg hKr
    have h4 := mul_nonneg hLengthNonneg hRadiusOffsetNonneg
    have h5 := mul_nonneg hListSumNonneg hNonneg36
    have hLengthMulTermNonneg := mul_nonneg hLengthNonneg hLower11
    have h7 := mul_nonneg hListSumNonneg hEpsilonStepNonneg
    have hLengthMulBoundNonneg := mul_nonneg hLengthNonneg hEpsilonOffsetNonneg
    have hSMulTermNonneg := mul_nonneg hS0 hStepCost
    have hSMulBoundNonneg := mul_nonneg hS0 hNonneg36
    have hSumMulKuNonneg := mul_nonneg hListSumNonneg hKu
    have hLengthMulFactorNonneg := mul_nonneg hLengthNonneg hUOffsetNonneg
    have h13 := mul_nonneg (mul_nonneg hListSumNonneg hθ) zero_le_two
    have hSMulKrNonneg := mul_nonneg hS0 hKr
    have hSMulFactorNonneg := mul_nonneg hS0 hEpsilonStepNonneg
    have hSMulKuNonneg := mul_nonneg hS0 hKu
    have hWeightNonneg := hW S
    have hScaleProductNonneg := mul_nonneg hWeightNonneg hLogBound28
    have hAWeightLogNonneg := mul_nonneg (mul_nonneg A.coe_nonneg hWeightNonneg) hLogBound28
    have hAMulLeOneMul : (A : ℝ) * (h * shiftedWeightSum η m f S * Real.log 2) ≤ 1 * (h * shiftedWeightSum η m f S * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) hScaleProductNonneg
    have hPowStepLe : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1) := by
      intro s hs
      calc Hn * J * (2 : ℝ) ^ (e s + 1) = 2 * Hn * J * 2 ^ e s := by rw [pow_succ]; ring
        _ ≤ 2 ^ G * 2 ^ e s := mul_le_mul_of_nonneg_right hG (by positivity)
        _ = 2 ^ (G + e s) := by rw [pow_add]
        _ ≤ 2 ^ e (s + 1) := pow_le_pow_right₀ (by norm_num) (by have := hg s hs; omega)
    have heBounds : ∀ α ≤ m, lo2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hiLevel := by
      intro α hα
      refine ⟨(hRange15 α hα).1, le_trans ?_ (hRange15 α hα).2⟩
      have : e α ≤ (S :: L).foldl incrementAt e α := le_foldl_incrementAt _ e α
      have : (e α : ℝ) ≤ ((S :: L).foldl incrementAt e α : ℕ) := by exact_mod_cast this
      linarith
    have hAC : 1 / 2 + 2 * S * (θ : ℝ) ≤ A := by linarith
    obtain ⟨stepWitness, hStepSpec⟩ := transfer_then_reset_zero_exponent hParams10 hRestriction4 hh hη.le he0 hS.1 hS.2 hPowStepLe heBounds hAC hA1 hD0 (by linarith)
      (by linarith) hErrorNonneg18 (by linarith) hε0 (by linarith) hNonneg36 hEpsilonStepNonneg hStepCost hPairOffsetNonneg hKr hRadiusOffsetNonneg hLower11 hUc (by linarith) hKu hUOffsetNonneg hVRateNonneg hVOffsetNonneg st
    have hle : (2 * S * θ : ℝ≥0) ≤ A := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith
    have hReducedACoe : (((A - 2 * S * θ : ℝ≥0)) : ℝ) = A - 2 * S * θ := by
      rw [NNReal.coe_sub hle]; push_cast; ring
    obtain ⟨inductionWitness, hInductionSpec⟩ := ih (e := incrementAt e S) (A := A - 2 * S * θ) (Uc := Uc - S * uStep - uOffset) (he0 := le_trans he0 (by exact_mod_cast le_foldl_incrementAt [S] e 0)) (hL := hTailBounds) (hV := hV')
      (hRange15 := fun α hα => ⟨le_trans (heBounds α hα).1 (by exact_mod_cast le_foldl_incrementAt [S] e α),
        (hRange15 α hα).2⟩)
      (hA := by rw [hReducedACoe]; linarith) (hA1 := tsub_le_self.trans hA1) (hD0 := by linarith)
      (hD := by linarith) (hR := by linarith) (hErrorNonneg18 := by linarith) (ho := by linarith)
      (hε0 := by linarith) (hε := by linarith) (hUc := by linarith) (hU := by linarith) (st := stepWitness)
    refine scaledStage_congr (g := fun δ => δ + S * hDeltaMul2 + deltaOffset + L.sum * hDeltaMul2 + L.length * deltaOffset) st
      ⟨inductionWitness, fun δ hδ => hInductionSpec (δ + S * hDeltaMul2 + deltaOffset) (hStepSpec δ hδ)⟩ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [tsub_tsub]
      congr 1
      push_cast [List.sum_cons]
      ring
    · rw [hsplit, hsum, hlen]; linarith
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; ring
    · rw [hsum, hlen]; linarith
    · intro δ; rw [hsum, hlen]; ring



end ZetaTheory.MatrixExpBound
