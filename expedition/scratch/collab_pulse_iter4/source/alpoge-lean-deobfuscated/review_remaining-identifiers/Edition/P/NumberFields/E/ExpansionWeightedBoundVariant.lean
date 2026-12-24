/- Reading edition
Bounds the step-scale error budget under admissible parameters with explicit logarithmic
powers, then combines initial inputs and stage reductions to establish the expansion
weighted bound reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

private theorem weighted_error_le_affine_height_margin (h : K.Admissible6) {ℓ N X₀ rootTerm : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hEllLeL : ℓ ≤ K.L) (hXNonneg17 : 0 ≤ X₀) (hLXLe : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hRootTermNonneg : 0 ≤ rootTerm) (hRootTermLe : rootTerm ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)) + 1) ≤
      N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) := by
  have hHAux := h.j_pos
  have hLamBound := h.eventually_lam_pos
  have hQ := h.qpow_pos
  have hL := h.L_pos
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg hNNonneg (mul_nonneg hLamBound.le hHAux.le)
  have hQPow8InvLog : (K.Q : ℝ) ^ 8 * K.invLogPow 50 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 8) (i := 42) (j := 50) (by norm_num)
  have hQPow31InvLog : (K.Q : ℝ) ^ 31 * K.invLogPow 73 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.L_mul_invLogPow 60
  have b₁ : ℓ * (N * K.invLogPow 50 * X₀) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hEllLeL hXNonneg17).trans hLXLe
    calc ℓ * (N * K.invLogPow 50 * X₀) = (N * K.invLogPow 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.invLogPow 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hNNonneg (h.errorBound_pos 50).le)
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by rw [← hQPow8InvLog]; ring
  have b₂ : ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50))) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hInvLogLe : K.invLogPow 50 ≤ K.lam := (h.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.invLogPow_zero
    have hSumLe2 : rootTerm + 2 * (N * K.invLogPow 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hInvLogLe hNNonneg
      linarith
    have hQAddTwoLe : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_mul_pow_le_pow (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_Q2]
    have hErrSixty := (h.errorBound_pos 60).le
    have hErrSeventy := (h.errorBound_pos 73).le
    calc ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)))
        ≤ K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hEllLeL (mul_le_mul_of_nonneg_left hSumLe2 hErrSixty)
            (mul_nonneg hErrSixty (add_nonneg hRootTermNonneg
              (mul_nonneg zero_le_two (mul_nonneg hNNonneg (h.errorBound_pos 50).le)))) hL.le
      _ = (K.invLogPow 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.invLogPow 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.invLogPow 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQAddTwoLe hErrSeventy) hP
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by rw [← hQPow31InvLog]; ring
  have b₃ : ℓ ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hLLeJ : K.L ≤ K.J := div_le_self hHAux.le (h.one_le_lam_pow 13)
    have h1 : 1 ≤ K.invLogPow 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_invLogPow (by norm_num)) hN) h.eventually_one_le_lam
    calc ℓ ≤ K.J := hEllLeL.trans hLLeJ
      _ ≤ (K.invLogPow 42 * N * K.lam) * K.J := le_mul_of_one_le_left hHAux.le h1
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.invLogPow 10 + 3 * K.invLogPow 42 ≤ K.invLogPow 9 := by
    have c₁ := h.hundred_mul_invLogPow_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_invLogPow_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.errorBound_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.errorBound_pos 9, h.errorBound_pos 10, h.errorBound_pos 42]
  have hMulLe := mul_le_mul_of_nonneg_right hm hP
  have hProdNonneg : 0 ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := mul_nonneg (h.errorBound_pos 42).le hP
  have hsplit : ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)) + 1) =
      ℓ * (N * K.invLogPow 50 * X₀) + ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50))) + ℓ := by ring
  have hgoal : N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) =
      K.invLogPow 9 * (N * (K.lam * K.J)) - 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) := by ring
  have hFinalLe : 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) ≤
      K.invLogPow 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.invLogPow 10 + 3 * K.invLogPow 42) * (N * (K.lam * K.J)) =
        2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem step_scale_estimate_reduction : expansionLowerBoundReduction := by
  intro initialInput hInitialConsequence initialStep hBaseStage hStageReduction secondConsequence A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have hInputApplied := initialInput K dep τ h hs
  have hConseqApplied := hInitialConsequence K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hMLogNonneg : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) hLogQNonneg
  have hEllLeL : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.xs2.1])
  obtain ⟨a, haLower, haUpper, haAux, haSpec⟩ :=
    initialStep K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hStage10 : K.WittRepresentable R.Z (K.indexedBlockRow (LayeredIndex K dep)) a y (N * K.invLogPow 50) 10 (K.Q ^ 10) :=
    hBaseStage K h (base_proof K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hCoordFamily.1 hInputApplied.injective9 hInputApplied.kind.2
      haLower haUpper hy
  have hGraded : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K h).2 R.Z (budget K dep τ) R.hCoordFamily hInputApplied.card.1).1 (fun α => (hInputApplied.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_mul_pow_le_pow_nat (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_Q_pow 10
    omega
  have dst := (secondConsequence K h R.Z (K.indexedBlockRow (LayeredIndex K dep)) a (prodA K dep τ) y R.y₀ (N * K.invLogPow 50) (K.invLogPow 60)
    10 100 (K.Q ^ 10) 1 hGraded hStage10 R.extension9 le_rfl (by norm_num) hc).2.1
  have hSmulY0 := ((A.bracket2 q).inner_le_busemann y ((m : ℝ≥0) • R.y₀)).1
  rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hSmulY0
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment) ≤
      Real.log ((q : ℕ) : ℝ) * (A.bracket2 q).b y (R.point2 q m) :=
    mul_le_mul_of_nonneg_left hSmulY0 hLogQNonneg
  have hXNonneg17 : 0 ≤ hRelation3 K.S (prodA K dep τ) 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hRootTermNonneg : 0 ≤ hRelation3 K.S a 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (blockMinGramForm K.S (fun x => (a x : ℝ))
      (fun x => (prodA K dep τ x : ℝ)) - (N * K.invLogPow 50 * hRelation3 K.S (prodA K dep τ) 0 +
        K.invLogPow 60 * (hRelation3 K.S a 0 + 2 * (N * K.invLogPow 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hMLogNonneg
  have hMainBound := weighted_error_le_affine_height_margin h (N := N) (Nat.one_le_cast.2 hN) hMLogNonneg hEllLeL hXNonneg17 hConseqApplied.all hRootTermNonneg haAux
  linarith [haSpec, hI, hb, hMainBound]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
