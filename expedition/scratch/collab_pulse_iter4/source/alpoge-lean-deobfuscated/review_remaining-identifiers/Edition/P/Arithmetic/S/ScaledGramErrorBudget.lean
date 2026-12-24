/- Reading edition
Combines bounds on two nonnegative quantities and a scale bounded by L to control
accumulated errors by an explicit inverse logarithmic expression.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n}

theorem step_budget_le (h : K.Admissible6) {ℓ N X₀ errTerm7 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ) (hEllLe5 : ℓ ≤ K.L) (hXNonneg13 : 0 ≤ X₀)
    (hLXBound : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2) (hErrNonneg10 : 0 ≤ errTerm7) (hErrLe15 : errTerm7 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (errTerm7 + 2 * (N * K.invLogPow 50)) + 1) ≤
      N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) := by
  have hHAux := h.j_pos
  have hLamBound := h.eventually_lam_pos
  have hQ := h.qpow_pos
  have hL := h.l_pos
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg hNNonneg (mul_nonneg hLamBound.le hHAux.le)
  have hQPowEight : (K.Q : ℝ) ^ 8 * K.invLogPow 50 = K.invLogPow 42 := h.q_pow_mul_inv_log_pow_of_eq_add (a := 8) (i := 42) (j := 50) (by norm_num)
  have hQPowThirtyOne : (K.Q : ℝ) ^ 31 * K.invLogPow 73 = K.invLogPow 42 := h.q_pow_mul_inv_log_pow_of_eq_add (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.l_mul_inv_log_pow 60
  have b₁ : ℓ * (N * K.invLogPow 50 * X₀) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := (mul_le_mul_of_nonneg_right hEllLe5 hXNonneg13).trans hLXBound
    calc ℓ * (N * K.invLogPow 50 * X₀) = (N * K.invLogPow 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.invLogPow 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hNNonneg (h.errorBound_pos 50).le)
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by rw [← hQPowEight]; ring
  have b₂ : ℓ * (K.invLogPow 60 * (errTerm7 + 2 * (N * K.invLogPow 50))) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hInvLogLe : K.invLogPow 50 ≤ K.lam := (h.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
    have hSumLe2 : errTerm7 + 2 * (N * K.invLogPow 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hInvLogLe hNNonneg
      linarith
    have hQAddTwoLe : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_mul_q_pow_le_of_lt_real (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_q_real]
    have hErrSixty := (h.errorBound_pos 60).le
    have hErrSeventy := (h.errorBound_pos 73).le
    calc ℓ * (K.invLogPow 60 * (errTerm7 + 2 * (N * K.invLogPow 50)))
        ≤ K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hEllLe5 (mul_le_mul_of_nonneg_left hSumLe2 hErrSixty)
            (mul_nonneg hErrSixty (add_nonneg hErrNonneg10 (mul_nonneg zero_le_two (mul_nonneg hNNonneg (h.errorBound_pos 50).le)))) hL.le
      _ = (K.invLogPow 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.invLogPow 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.invLogPow 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQAddTwoLe hErrSeventy) hP
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by rw [← hQPowThirtyOne]; ring
  have b₃ : ℓ ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hLLeJ : K.L ≤ K.J := div_le_self hHAux.le (h.one_le_lam_pow 13)
    have h1 : 1 ≤ K.invLogPow 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (h.one_le_inv_log_pow_of_le_sixty (by norm_num)) hN) h.eventually_one_le_lam
    calc ℓ ≤ K.J := hEllLe5.trans hLLeJ
      _ ≤ (K.invLogPow 42 * N * K.lam) * K.J := le_mul_of_one_le_left hHAux.le h1
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.invLogPow 10 + 3 * K.invLogPow 42 ≤ K.invLogPow 9 := by
    have c₁ := h.hundred_mul_inv_log_pow_le_of_lt (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_inv_log_pow_le_of_lt (i := 41) (j := 42) (by norm_num)
    have c₃ := h.errorBound_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.errorBound_pos 9, h.errorBound_pos 10, h.errorBound_pos 42]
  have hMulLe := mul_le_mul_of_nonneg_right hm hP
  have hProdNonneg : 0 ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := mul_nonneg (h.errorBound_pos 42).le hP
  have hsplit : ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (errTerm7 + 2 * (N * K.invLogPow 50)) + 1) =
      ℓ * (N * K.invLogPow 50 * X₀) + ℓ * (K.invLogPow 60 * (errTerm7 + 2 * (N * K.invLogPow 50))) + ℓ := by ring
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

theorem initialStage_holds : InitialStageReduction := by
  intro hInitial hInitialInput hInitialConseq hInitialStep hFirstConseq hAuxInput hSecondConseq
  intro A d n ι _ _ K dep τ h hs R q m hg N s t y hN hst hy
  have hInputApplied := hInitialInput K dep τ h hs
  have hConseqApplied := hInitialConseq K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hLogQNonneg : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hMLogNonneg : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) hLogQNonneg
  have hEllLe5 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.xs2.1])
  obtain ⟨a, haLower, haUpper, haAux, haSpec⟩ :=
    hInitialStep K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepAt : K.WittRepresentable R.Z a y (N * K.invLogPow 50) 10 (K.Q ^ 10) :=
    (hFirstConseq K h (LayeredIndex K dep)).ext (base_proof K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ hInputApplied.injective8 haLower haUpper hy
  have hSizeBound : StructuralData K.S R.Z (10 * K.π) 0 :=
    (hAuxInput K h R.Z R.Z (budget K dep) 1 R.hCoordFamily (fun α => (hInputApplied.size α).2) hInputApplied.card.1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_mul_q_pow_le_of_lt (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_q_pow 10
    omega
  have dst := (hSecondConseq K h R.Z a (prodA K dep τ) y R.y₀ (N * K.invLogPow 50) (K.invLogPow 60) 10 100 (K.Q ^ 10) 1 hSizeBound hDepAt R.extension9
    le_rfl (by norm_num) hc).2.1
  have hPlaceAux := ((A.pl q).inner_le_busemann y ((m : ℝ≥0) • R.y₀)).1
  rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hPlaceAux
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment) ≤ Real.log ((q : ℕ) : ℝ) * (A.pl q).b y (R.point2 q m) :=
    mul_le_mul_of_nonneg_left hPlaceAux hLogQNonneg
  have hXNonneg13 : 0 ≤ hRelation3 K.S (prodA K dep τ) 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hErrNonneg10 : 0 ≤ hRelation3 K.S a 0 := by unfold hRelation3; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (blockMinGramForm K.S (fun x => (a x : ℝ)) (fun x => (prodA K dep τ x : ℝ)) -
      (N * K.invLogPow 50 * hRelation3 K.S (prodA K dep τ) 0 + K.invLogPow 60 * (hRelation3 K.S a 0 + 2 * (N * K.invLogPow 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hMLogNonneg
  have hMainBound := step_budget_le h (N := N) (Nat.one_le_cast.2 hN) hMLogNonneg hEllLe5 hXNonneg13 hConseqApplied.all hErrNonneg10 haAux
  linarith [haSpec, hI, hb, hMainBound]

end ArithmeticCore.E.InfiniteDepthScaling
