/- Reading edition
Shows that a row operation cancels the shear at a slot of depth one and verifies that
inverse renaming restores the original family.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependenciesPart2
import P.Arithmetic.V.ValueContextPowerAndErrorArithmeticPart2
import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness
import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace DepthOneShear

theorem transvection_elem_one_zero {σ : Type} [DecidableEq σ] (Z : σ → IntegerObservable) (α γ : σ) : transvectionElem Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [transvectionElem]
  · simp [transvectionElem, Function.update_of_ne hx]

theorem row_comb_eq_pointwise_update {σ : Type} [DecidableEq σ] (Z : σ → IntegerObservable) (α γ : σ) (β χ : ℤ) :
    transvectionElem Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [transvectionElem]
  · simp [transvectionElem, hx, Function.update_of_ne hx]

theorem rename_inv_rename2 {σ : Type} (g : finiteRenamingGroup) (Z : σ → IntegerObservable) : renameFamily2 g⁻¹ (renameFamily2 g Z) = Z := by
  funext α
  exact AuxiliaryTheory.PrimeCoordinates.RenamingInvariance.rename_inv_rename g (Z α)

theorem exists_unique_slot_of_depth_one {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : SignedDigitExpansion dep, G.SignedDigitExpansion.slot b₀ = l ∧ G.SignedDigitExpansion.depth3 b₀ = 0 ∧ ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem transvection_survives_eq_update_zero {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : IsPlaneNorm dep → IntegerObservable) (z : ι → ℤ) (l : ι)
    (b₀ : SignedDigitExpansion dep) (hb₀ : G.SignedDigitExpansion.slot b₀ = l) (huniq : ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = b₀) :
    transvectionElem (G.survives dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.survives dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [transvectionElem, G.survives]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [transvectionElem, G.survives, hb₀]
    · have hl : G.SignedDigitExpansion.slot β ≠ l := fun h => hβ (huniq β h)
      simp [transvectionElem, G.survives, hβ, hl]

end DepthOneShear

theorem masterChain_holds : MasterChainReduction := by
  intro infiniteDepthScalingLaws initialInput hInitialConsequence boundedFiltrationLaws firstConsequence stepConsequence linkedInput linkedConsequence initialJointConsequence linkedStepConsequence
  intro A d n ι _ _ K dep τ a hN2 shape V z l u g b s hz hDepthPos hZCoord hu hg0 hGLeQ hs
  have hN : K.Admissible6 := hN2.num
  obtain ⟨b₀, hDigitIndex, hDigitSign, hDigitUnique⟩ := DepthOneShear.exists_unique_slot_of_depth_one hDepthPos
  have hIndicatorEq : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hDigitIndex]
    · have hIndexNe : G.SignedDigitExpansion.slot β ≠ l := fun h => hβ (hDigitUnique β h)
      simp [hβ, hIndexNe]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : SignedDigitExpansion dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hIndicatorEq β]
    constructor
    · split_ifs <;> simp
    · simp
  have hStrictWeight : hasNormalizedWeights s (0 : SignedDigitExpansion dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hIndicatorEq b₀, if_pos rfl]; norm_num)⟩
  have mk := boundedFiltrationLaws K hN
  have rk := firstConsequence K hN (IsPlaneNorm dep)
  have hInitialInput := initialInput K dep τ hN shape
  have hInitialConsequenceAt := hInitialConsequence K dep τ hN shape
  obtain ⟨-, -, box_approx_rename, -, disagreement_map, -⟩ := infiniteDepthScalingLaws.var
  obtain ⟨e1, e2, -⟩ := infiniteDepthScalingLaws.steps
  have both_finiteness_of_orthogonality := infiniteDepthScalingLaws.exact.both_finiteness_of_orthogonality
  obtain ⟨representative, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have hFalseWeightCondition : InterlacingTails (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 b₀) (0 + 1) := by
      funext j
      simp [G.wt, scaledCoordWeight, hDigitSign, hIndicatorEq]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = scaledCoordWeight (G.SignedDigitExpansion.depth3 b₀) 0 := by
      funext j
      simp [G.wt, scaledCoordWeight, hDigitSign]
    rw [e₁, e₀]
    exact hInitialInput.hStepRel2 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (hInitialConsequenceAt.weight_bounds 1 s 0 hwk).2
    have h₂ := hN.hundred_mul_q_pow_le_of_lt_real (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.qpow_pos
    rw [pow_one] at h₂
    linarith
  have hDigitPairCondition : K.TransvectionHypotheses (renameFamily2 (a.mv z) a.F) a.finiteBlockFiltration (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { hCoordFamily := box_approx_rename a.F a.finiteBlockFiltration 0 a.hCoordFamily (a.mv z)
      hundred_le_lam := fun δ => (a.size δ).2
      card := hInitialInput.card.2.2
      ne := by simp
      widthGap := a.widthGap b₀
      hCardBound4 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 representative
      shifted_power_root_bound := rk.mv a.F _ _ _ _ _ (a.mv z) a.hCoordFamily.1 hrp
      isPairCompatible := hFalseWeightCondition
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := hN2.con _ _ _ _ _ _ hDigitPairCondition
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hZCoordLeExp : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l = Real.exp (a.SubmodulesInCoordinateSpan l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.SubmodulesInCoordinateSpan l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.hMax2 l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.j_pos.le (hN.one_le_lam_pow 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.SubmodulesInCoordinateSpan l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hZCoord.le⟩
  have hS0Pos : 0 < s₀ := by omega
  have hDvd : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have hCastSEqZ : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have hSLeExp : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := hCastSEqZ ▸ hZCoordLeExp
  have hLogNonneg30 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hLogULe : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.j_pos]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hS0Pos hDvd
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have hTwoLeKk : 2 ≤ K.k := hN.nodes.1
  have hKPos : 0 < K.k := by omega
  have hCastKPos : (0 : ℝ) < K.k := by exact_mod_cast hKPos
  obtain ⟨hC₁, hC₂, hThirdBound, -⟩ := hN.ceil_inv_log_pow_four_bounds
  have hGSigNonneg : 0 ≤ g * K.sig := mul_nonneg hg0 hN.sig_pos.le
  have hOneLeInvLogPowFour : 1 ≤ K.invLogPow 4 := hN.one_le_inv_log_pow_of_le_sixty (by norm_num)
  have hDoubleLeInvLogPowFiftyTwo : (K.k : ℝ) * (2 * K.invLogPow 60) ≤ K.k * K.invLogPow 52 := by
    have h₁ := hN.hundred_mul_inv_log_pow_le_of_lt (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.errorBound_antitone (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.errorBound_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) hCastKPos.le
  have hDoubleLeInvLogPowFifty : (K.k : ℝ) * (2 * K.invLogPow 60) ≤ K.k * K.invLogPow 50 := by
    have h₁ := hN.errorBound_antitone (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hCastKPos.le
    linarith
  have hTwoLeQPowTen : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_mul_q_pow_le_of_lt (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hSumsLeQPowNine : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_q_pow_le_of_lt (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, hCCondition⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.invLogPow 4⌉₊)
    ((K.k : ℤ) * V.level2 s 0 b - ((K.k * ⌈K.invLogPow 4⌉₊ : ℕ) : ℤ)) hS0Pos hDvd (Nat.mul_pos hKPos hThirdBound)
  have hIntLowerLtC : (K.k : ℤ) * V.level2 s 0 b - (K.k : ℤ) * (⌈K.invLogPow 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hCLeIntUpper : c ≤ (K.k : ℤ) * V.level2 s 0 b := by
    push_cast at hc₂
    linarith
  have hRealLowerLtC : (K.k : ℝ) * (V.level2 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.invLogPow 4⌉₊ : ℝ) < c := by exact_mod_cast hIntLowerLtC
  have hCLeRealUpper : (c : ℝ) ≤ (K.k : ℝ) * (V.level2 s 0 b : ℝ) := by exact_mod_cast hCLeIntUpper
  have hQuotientSubBounds : -(⌈K.invLogPow 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.level2 s 0 b ∧ (c : ℝ) / K.k - V.level2 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.level2 s 0 b = ((c : ℝ) - K.k * V.level2 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hCastKPos]
      linarith
    · rw [div_le_iff₀ hCastKPos]
      linarith
  have hAbsQuotientSubLe : |(c : ℝ) / K.k - V.level2 s 0 b| ≤ 2 * K.invLogPow 4 := by
    rw [abs_le]
    constructor <;> linarith [hQuotientSubBounds.1, hQuotientSubBounds.2]
  have hw₁ := V.joinShiftedUnit s 0 b
  have hw₂ := V.joinShiftedUnit s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one hGSigNonneg
  have hCastShiftedC : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have hShiftedQuotientError : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.level2 s 0 (b - g)| ≤ 5 * K.invLogPow 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [hCastShiftedC]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [hQuotientSubBounds.1, hQuotientSubBounds.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have hRepZero := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, DepthOneShear.transvection_elem_one_zero] at hRepZero
  have hZeroRepBound : K.WittRepresentable (G.survives dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.invLogPow 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.hAdapted9 z hz) hRepZero) hDoubleLeInvLogPowFiftyTwo (by norm_num) le_rfl
  have hInverseMove := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ hDigitPairCondition.hCoordFamily.1 hRepZero
  rw [DepthOneShear.rename_inv_rename2] at hInverseMove
  have hHL := linkedInput a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) hKPos hwk
    (rk.mono _ _ _ _ _ _ _ _ _ hInverseMove hDoubleLeInvLogPowFifty (by norm_num) hTwoLeQPowTen)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) hRepZero.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at hCCondition
  have hTransvectionAdapted : IsAdapted (transvectionElem (renameFamily2 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (transvectionElem (G.survives dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [DepthOneShear.row_comb_eq_pointwise_update, DepthOneShear.row_comb_eq_pointwise_update]
    exact disagreement_map _ _ _ (a.hAdapted9 z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have hOffsetBound := rk.off _ _ _ _ _ 97 _ hTransvectionAdapted (hrep s₀ hSLeExp)
  rw [hs₀, DepthOneShear.transvection_survives_eq_update_zero a.F z l b₀ hDigitIndex hDigitUnique] at hOffsetBound
  have hSOrZero : ∀ β, s β ≤ (0 : SignedDigitExpansion dep → ℝ≥0) β ∨ Function.update z l 0 (G.SignedDigitExpansion.slot β) = 0 := by
    intro β
    by_cases hβ : G.SignedDigitExpansion.slot β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have hShiftedRepBound : K.WittRepresentable (G.survives dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.invLogPow 60)) 97 2 := by
    rw [stepConsequence K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [stepConsequence K a.F (Function.update z l 0) s 0 _ _ _ _ _ hSOrZero] at hOffsetBound
  have ts₁ := linkedConsequence a hN shape K.k 2 z s 0 (h 0) c (V.level2 s 0 b) (2 * K.invLogPow 4) hKPos hStrictWeight hZeroRepBound hAbsQuotientSubLe
  have ts₂ := linkedConsequence a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.level2 s 0 (b - g))
    (5 * K.invLogPow 4) hKPos hStrictWeight (rk.mono _ _ _ _ _ _ _ _ _ hShiftedRepBound hDoubleLeInvLogPowFiftyTwo (by norm_num) le_rfl) hShiftedQuotientError
  rw [hCastShiftedC] at ts₂
  have hZeroAdmissible2 : a.IsAdmissibleExtension 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hLinkedAtZ := ((linkedStepConsequence a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hStrictWeight⟩).1
  have hLinkedAtZero := ((linkedStepConsequence a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hZeroAdmissible2, hStrictWeight⟩).1
  have dA := (initialJointConsequence a hN shape).2 _ _ (a.exponent_arith_bound z s 0 (V.level2 s 0 b)) _ _ _ _ hLinkedAtZ ts₁ hSumsLeQPowNine.1
  have hJointAtShift := (initialJointConsequence a hN shape).2 _ _ (a.exponent_arith_bound 0 s 0 (V.level2 s 0 (b - g))) _ _ _ _ ts₂ hLinkedAtZero hSumsLeQPowNine.2
  have hStepEstimate := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : Preliminaries.weightedShiftedRelation A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.invLogPow 5 * K.J := by
    have hInvLogPowProduct : K.invLogPow 4 * K.invLogPow 5 = K.invLogPow 9 * K.lam := by
      rw [ValueContext.Admissible6.inv_log_pow_mul_inv_log_pow]
    have hJLeScaledJ : K.J ≤ K.k * K.invLogPow 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast hKPos
      have h₂ : (1 : ℝ) ≤ K.k * K.invLogPow 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.one_le_inv_log_pow_of_le_sixty (by norm_num)))
          hN.eventually_one_le_lam
      exact le_mul_of_one_le_left hN.j_pos.le h₂
    have hScaledInvLogPowLe : (K.k : ℝ) * (K.invLogPow 60 * K.lam * K.J) ≤ K.k * (K.invLogPow 9 * K.lam * K.J) := by
      have h₁ := hN.errorBound_antitone (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.eventually_lam_pos.le) hN.j_pos.le
      exact mul_le_mul_of_nonneg_left h₂ hCastKPos.le
    have hScaledDBound := mul_le_mul_of_nonneg_left hD hCastKPos.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hCastKPos.le) hStepEstimate
    push_cast at hCCondition
    have key : (K.k : ℝ) * K.invLogPow 4 * Preliminaries.weightedShiftedRelation A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) := by
      have e : (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) = 5 * (K.k * K.invLogPow 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) = 5 * (K.k * (K.invLogPow 4 * K.invLogPow 5) * K.J) by ring, hInvLogPowProduct]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos hCastKPos (hN.errorBound_pos 4))
  have hmono := (both_finiteness_of_orthogonality A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ hGSigNonneg hG₁
  have hSigLeLam : K.sig ≤ K.lam := by linarith [hN.sig_bounds_in_terms_of_lam.2, hN.eventually_lam_pos]
  have hGSigLeQLam : g * K.sig ≤ K.Q * K.lam := mul_le_mul hGLeQ hSigLeLam hN.sig_pos.le hN.qpow_pos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.hundred_mul_div_pow_le_of_lt (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.hundred_mul_div_pow_le_of_lt (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hLamNeZero := hN.eventually_lam_pos.ne'
  have hq4 := (hN.prime_pow_real_pos 4).ne'
  have hq3 := (hN.prime_pow_real_pos 3).ne'
  have hr₁ : 2 * (2 * K.invLogPow 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ValueContext.Admissible6.inv_log_pow_eq_div]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.invLogPow 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ValueContext.Admissible6.inv_log_pow_eq_div]
    field_simp
    ring
  have hd : ValuedLattice.dist2 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValuedLattice.dist2 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at hJointAtShift
    refine (add_le_add dA hJointAtShift).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ ValuedLattice.dist2 (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [ValuedLattice.valDist_eq_rel_add_rel]
    linarith [ValuedLattice.rel_nonneg ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ ValuedLattice.dist2 ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [ValuedLattice.valDist_eq_rel_add_rel]
    linarith [ValuedLattice.rel_nonneg (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have hRelSumNonneg : 0 ≤ ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _)
  have hWeightedRelSumLe : Real.log u * (g * K.sig) * (ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.invLogPow 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul hLogULe hGSigLeQLam hGSigNonneg (by linarith [hN.j_pos])
    have h₂ := mul_le_mul h₁ hrel hRelSumNonneg
      (by have := hN.j_pos; have := hN.qpow_pos; have := hN.eventually_lam_pos; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.invLogPow 3 * K.J := by
      rw [ValueContext.Admissible6.inv_log_pow_eq_div]
      field_simp
      ring
    linarith
  have hfin : 90 * K.invLogPow 3 * K.J + 5 * K.invLogPow 5 * K.J ≤ 3 * K.invLogPow 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_inv_log_pow_le_of_lt (i := 2) (j := 3) (by norm_num)) hN.j_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.hundred_mul_inv_log_pow_le_of_lt (i := 2) (j := 5) (by norm_num)) hN.j_pos.le
    have h₃ := mul_pos (hN.errorBound_pos 2) hN.j_pos
    linarith
  calc Preliminaries.weightedShiftedRelation A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ Preliminaries.weightedShiftedRelation A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + Preliminaries.weightedShiftedRelation A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ hGSigNonneg
    _ ≤ Preliminaries.weightedShiftedRelation A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (Preliminaries.weightedShiftedRelation A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + Preliminaries.weightedShiftedRelation A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ hGSigNonneg)
    _ ≤ Real.log u * (g * K.sig) * ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.invLogPow 5 * K.J + Real.log u * (g * K.sig) * ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ hGSigNonneg).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ hGSigNonneg).2)
    _ = Real.log u * (g * K.sig) * (ValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + ValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.invLogPow 5 * K.J := by ring
    _ ≤ 90 * K.invLogPow 3 * K.J + 5 * K.invLogPow 5 * K.J := by linarith
    _ ≤ 3 * K.invLogPow 2 * K.J := hfin

end ArithmeticCore.E.InfiniteDepthScaling
