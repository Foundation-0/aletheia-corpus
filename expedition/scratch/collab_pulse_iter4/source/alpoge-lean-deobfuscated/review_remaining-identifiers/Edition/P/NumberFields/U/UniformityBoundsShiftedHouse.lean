/- Reading edition
Variant of the uniformity bounds file in which the house estimate allows coefficient
bounds shifted by an offset per index, while the shear identity and length chains are
unchanged.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Auxiliary.V.ValuedModularLatticesAndCompleteness
import P.Auxiliary.S.SingleLevelElementsAndShearBounds
import P.NumberFields.C.CoordinateOffsetsAndSmallIntegerVanishing

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace UniformityBounds

private theorem exists_unique_digit_of_dep_one {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : SignedDigitExpansion dep, G.SignedDigitExpansion.slot b₀ = l ∧ G.SignedDigitExpansion.depth3 b₀ = 0 ∧ ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem scaled_coord_weight_eq_prefix_weight {n o : ℕ} (ho : o < n) (i : ℕ) :
    (scaledCoordWeight (n := n) o i : Fin n → ℝ≥0) = prefixWeight ⟨o, ho⟩ i := by
  funext j
  unfold scaledCoordWeight prefixWeight
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : LocalExpansionData} {n : ℕ}

private theorem val_add17 (K : ValueContext A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [ValueContext.val, add_mul, Finset.sum_add_distrib]

private theorem val_zero2 (K : ValueContext A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [ValueContext.val]

private theorem val_single_empty (K : ValueContext A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.CoordPolynomial) := by
  simp [ValueContext.val, Pi.single_apply, K.monEmpty]

private theorem shear_of_single_slot_update {ι : Type} [DecidableEq ι] (K : ValueContext A n) {dep : ι → ℕ} {l : ι}
    {b₀ : SignedDigitExpansion dep} (hb₀ : G.SignedDigitExpansion.slot b₀ = l) (huniq : ∀ β : SignedDigitExpansion dep, G.SignedDigitExpansion.slot β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.CoordPolynomial) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (hValEq14 : K.val (z' l) = K.val (z l) + c) :
    addRowsWithCoefficients (fun _ : Unit => ((b₀, false) : IsPlaneNorm dep)) (fun _ => (b₀, true)) (fun _ => c)
      (shearedCoordinateRows K dep z) = shearedCoordinateRows K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [addRowsWithCoefficients, shearedCoordinateRows, G.survives]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [addRowsWithCoefficients, shearedCoordinateRows, G.survives, hb₀, hValEq14, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.SignedDigitExpansion.slot β ≠ l := fun h => hβ (huniq β h)
      have hNe : ((b₀, false) : IsPlaneNorm dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [addRowsWithCoefficients, shearedCoordinateRows, G.survives, hNe, hoff _ hl]

private theorem rel_le_one (X Y : A.M.Sub Unit) : ValuedLattice.rel X Y ≤ 1 := by
  have mass : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have h₁ := CompleteValuedLattice.val_le_total X
  have h₂ := CompleteValuedLattice.val_nonneg (X ⊓ Y)
  rw [ValuedLattice.rel]
  linarith

private theorem logHouse_val_le (house : LogNormAndHouseBounds) (K : ValueContext A n) (hN : K.Admissible6) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.agreeOff I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.agreeOff I)) :
    logHouse (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have hJDivNonneg : 0 ≤ K.J / K.Q := div_nonneg hN.j_pos.le hN.qpow_pos.le
  have hXNonneg : 0 ≤ X := by linarith [hX ∅, (hN.coordinate_offset_bounds ∅).1]
  have hTermLe : ∀ I, logHouse ((c I : A.CoordPolynomial) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.CoordPolynomial) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 (c I) (X - K.agreeOff I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.CoordPolynomial) * K.mon I)
    (X + K.J / K.Q) (add_nonneg hXNonneg hJDivNonneg) hTermLe).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hPowLeExp : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 hPowLeExp
    have hr := hN.field.2.1
    linarith
  simp only [ValueContext.val]
  linarith

private theorem length_le_of_gram_product {K : ValueContext A n} (hN : K.Admissible6) {len G unitSize r : ℝ}
    (hlen : len ≤ G * unitSize * r) (hGNonneg : 0 ≤ G) (hGLe16 : G ≤ K.Q * K.lam) (hNonneg64 : 0 ≤ unitSize)
    (hlu : unitSize ≤ K.hXAux) (hr : r ≤ 1) : len ≤ 3 * K.invLogPow 2 * K.J := by
  have hJPos := hN.j_pos
  have hXLe : K.hXAux ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.xs2.2.1, hN.xs2.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.invLogPow 59 * K.J := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    have := (hN.prime_pow_real_pos 59).ne'
    field_simp
  have h₁ : G * unitSize * r ≤ G * K.hXAux := by
    have := mul_le_mul_of_nonneg_left hlu hGNonneg
    have h0 : 0 ≤ G * unitSize := mul_nonneg hGNonneg hNonneg64
    nlinarith
  have h₂ : G * K.hXAux ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul hGLe16 hXLe (by linarith [hN.xs2.1]) (mul_nonneg hN.qpow_pos.le hN.eventually_lam_pos.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.errorBound_antitone (i := 2) (j := 59) (by norm_num)) hJPos.le
  have h₄ := mul_pos (hN.errorBound_pos 2) hJPos
  linarith

private theorem mid_bound_of_weighted_degree {K : ValueContext A n} (hN : K.Admissible6) {mid Lw highWeight2 sectionDefect hg sizeLogCost : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.invLogPow 4 ≤ Lw)
    (hMidLe : Lw * mid ≤ K.k * highWeight2 - sectionDefect + sizeLogCost) (hHL : K.k * (hg - 3 * K.invLogPow 9 * K.lam * K.J) ≤ sectionDefect)
    (hHighLe : highWeight2 ≤ hg + K.invLogPow 60 * K.lam * K.J) (hLeJ4 : sizeLogCost ≤ K.J) : mid ≤ 5 * K.invLogPow 5 * K.J := by
  have hkPos8 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have hJPos := hN.j_pos
  have hInvLogMul : K.invLogPow 4 * K.invLogPow 5 = K.invLogPow 9 * K.lam := ValueContext.Admissible6.invLogPow_mul_invLogPow 4 5
  have hJLe : K.J ≤ K.k * K.invLogPow 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.invLogPow 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.one_le_invLogPow (by norm_num))) hN.eventually_one_le_lam
    exact le_mul_of_one_le_left hJPos.le h₂
  have hScaledInvLogPowLe : (K.k : ℝ) * (K.invLogPow 60 * K.lam * K.J) ≤ K.k * (K.invLogPow 9 * K.lam * K.J) := by
    have h₁ := hN.errorBound_antitone (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.eventually_lam_pos.le) hJPos.le
    exact mul_le_mul_of_nonneg_left h₂ hkPos8.le
  have hMulLe := mul_le_mul_of_nonneg_left hHighLe hkPos8.le
  have hMidLe2 : (K.k : ℝ) * K.invLogPow 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.invLogPow 4 * mid ≤ (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) := by
    have e : (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) = 5 * (K.k * K.invLogPow 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.invLogPow 4 * (5 * K.invLogPow 5 * K.J) = 5 * (K.k * (K.invLogPow 4 * K.invLogPow 5) * K.J) by
        ring, hInvLogMul]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos hkPos8 (hN.errorBound_pos 4))

private theorem total_length_le_of_split {K : ValueContext A n} (hN : K.Admissible6)
    {total4 firstTerm midVal midBound secondTerm G r₁ r₂ d₁ d₂ : ℝ} (t₁ : total4 ≤ firstTerm + midVal) (t₂ : midVal ≤ midBound + secondTerm)
    (l₁ : firstTerm ≤ G * r₁) (l₂ : secondTerm ≤ G * r₂) (hmid : midBound ≤ 5 * K.invLogPow 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.invLogPow 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (hdTwoLe : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.invLogPow 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : total4 ≤ 3 * K.invLogPow 2 * K.J := by
  have hJPos := hN.j_pos
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.hundred_mul_div_pow_le (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.hundred_mul_div_pow_le (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.prime_pow_real_pos 4).ne'
  have hLamNe := hN.eventually_lam_pos.ne'
  have hr₁' : 2 * (2 * K.invLogPow 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.invLogPow 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at hdTwoLe
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have hProdNonneg : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.qpow_pos
    have := hN.eventually_lam_pos
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) hProdNonneg
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.invLogPow 3 * K.J := by
    rw [ValueContext.Admissible6.invLogPow_eq]
    have := (hN.prime_pow_real_pos 3).ne'
    field_simp
    ring
  have hfin : 90 * K.invLogPow 3 * K.J + 5 * K.invLogPow 5 * K.J ≤ 3 * K.invLogPow 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 2) (j := 3) (by norm_num)) hJPos.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 2) (j := 5) (by norm_num)) hJPos.le
    have h₄ := mul_pos (hN.errorBound_pos 2) hJPos
    linarith
  linarith

end UniformityBounds

theorem uniformity_bounds_holds : UniformityBoundsReduction := by
  intro house hFiltration hFirstCons hStageInput hStepCons hIntermediate hWeightedDeg hLinkedCons hInitialJoint hLinkedStep A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz hCoordinateDependence hWitness hu hEqn3 hGZeroNonneg hG₁ hG₂ hs
  obtain ⟨b₀, hDigit, hDigitBound, hDigitUnique⟩ := UniformityBounds.exists_unique_digit_of_dep_one hCoordinateDependence
  have hIndicatorEq : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hDigit]
    · have hIndexNe : G.SignedDigitExpansion.slot β ≠ l := fun h => hβ (hDigitUnique β h)
      simp [hβ, hIndexNe]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : SignedDigitExpansion dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hIndicatorEq β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInitial : hasNormalizedWeights s (0 : SignedDigitExpansion dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hIndicatorEq b₀]; simp)⟩
  have mk := hFiltration K hN
  obtain ⟨-, hframe⟩ := hStageInput K
  have additionLawsExistIff := K.S.additionLawsExistIff
  obtain ⟨hRep, hRepSpec, hHighLe, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, AuxiliaryTheory.PrimeCoordinates.Loc (a.F α) := a.hCoordFamily.1
  have hQPos := hN.qpow_pos
  have hJPos := hN.j_pos
  have hTwoLeK : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have hKPos : 0 < K.k := by omega
  have hkPos8 : (0 : ℝ) < K.k := by exact_mod_cast hKPos
  have hKLeExp : (K.k : ℝ) ≤ Real.exp K.hXAux := hN.nodes.2.2.2.2.1
  have hXLeJ : K.hXAux ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left hJPos.le (hN.prime_pow_real_pos 12)
      (hN.pow_mono2 (i := 12) (j := 60) (by norm_num))
    linarith [hN.xs2.2.1, hN.xs2.2.2.1]
  have hSigLeLam : K.sig ≤ K.lam := by linarith [hN.sig_bounds.2, hN.eventually_lam_pos]
  have hLamPos := hN.sig_pos
  have hGLe16 : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul hGZeroNonneg hSigLeLam hLamPos.le hQPos.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hWitness (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have hLenLe := additionLawsExistIff.len.le a.q (u ^ G₀)
  have hRelBound : ∀ X Y : A.M.Sub Unit,
      A.B.relativeHeightAwayFrom a.q (u ^ G₀) X Y ≤ G₀ * logNorm2 u * ValuedLattice.rel X Y := by
    intro X Y
    rw [← hEqn3]
    exact (hLenLe X Y huG).2
  have hBoundTwo : ∀ z' : ι → K.C → ℤ, a.IsAdmissibleExtension z' → HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have hNonneg64 : 0 ≤ logNorm2 u := (house u 0).1
  have hQNatCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hThreeXLe : 3 * K.x ≤ a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply hWitness
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos hQNatCastPos (a.SubmodulesInCoordinateSpan l)), Real.log_pow] at h₁
      exact hN.int_eq_zero_of_small_exp_bound hlt (by norm_num) h₁
    rw [h0]
    exact UniformityBounds.val_zero2 K
  have hEvalEq : K.width_params_exist (a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [ValueContext.width_params_exist, if_pos hThreeXLe, ValueContext.agreeOff, if_pos rfl, sub_zero]
  let augmentedCoords : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let weightedSections : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have hWeightNe : ∀ v, weightedSections v ≠ 0 := fun v => by simp only [weightedSections]; omega
  by_cases hValInRange : ∃ v, -K.val (z l) = ((weightedSections v : ℤ) : A.CoordPolynomial)
  ·
    obtain ⟨v, hv'⟩ := hValInRange
    have hValEq : K.val (z l) = ((-(weightedSections v) : ℤ) : A.CoordPolynomial) := by rw [Int.cast_neg, ← hv', neg_neg]
    have hLogNormLe : logNorm2 u ≤ K.hXAux := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hWitness hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 (-(weightedSections v)) K.hXAux (by linarith [hN.xs2.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [weightedSections]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [hValEq] at h₁ h₂
      linarith
    exact UniformityBounds.length_le_of_gram_product hN (hRelBound _ _) (Nat.cast_nonneg G₀) hGLe16 hNonneg64 hLogNormLe
      (UniformityBounds.rel_le_one _ _)
  simp only [not_exists] at hValInRange
  have hAugBound : ∀ v, HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 (augmentedCoords v) := by
    intro v l' I
    have h₁ := hz l' I
    have hOneLePow : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.hXAux ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 hXLeJ
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have hSingleAbs : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l' * Real.exp (K.width_params_exist (a.SubmodulesInCoordinateSpan l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [hEvalEq]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((augmentedCoords v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [augmentedCoords, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l' * Real.exp (K.width_params_exist (a.SubmodulesInCoordinateSpan l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have hValAug : ∀ v, K.val (augmentedCoords v l) = K.val (z l) + ((weightedSections v : ℤ) : A.CoordPolynomial) := by
    intro v
    simp only [augmentedCoords, weightedSections, Pi.add_apply, Pi.single_eq_same]
    rw [UniformityBounds.val_add17, UniformityBounds.val_single_empty]
  have hAugFrame : ∀ v, IsAdapted (renameFamily2 (a.mv (augmentedCoords v)) a.F) (map_mem2 (pairedCoordinateShear K dep (augmentedCoords v)) a.F) K.π ∧
      IsRowFormPullback (pairedCoordinateShear K dep (augmentedCoords v)) (K.indexedBlockRow (IsPlaneNorm dep))
        (addRowsWithCoefficients (fun _ : Unit => ((b₀, false) : IsPlaneNorm dep)) (fun _ => (b₀, true))
          (fun _ => ((weightedSections v : ℤ) : A.CoordPolynomial)) (shearedCoordinateRows K dep z)) := by
    intro v
    refine ⟨a.hAdapted9 _ (hAugBound v), ?_⟩
    have hp := (hframe dep (augmentedCoords v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [UniformityBounds.shear_of_single_slot_update K hDigit hDigitUnique z (augmentedCoords v) _ (fun l' hl' => by
      simp [augmentedCoords, Pi.single_eq_of_ne hl']) (hValAug v)]
  have hWeightSum : InterlacingTails (fun j : Fin n => G.wt dep s 0 (((b₀, false) : IsPlaneNorm dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : IsPlaneNorm dep), j)) := by
    have ho : G.SignedDigitExpansion.depth3 b₀ < n := by rw [hDigitBound]; exact hN.bitsBound
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : IsPlaneNorm dep), j)) =
        scaledCoordWeight (G.SignedDigitExpansion.depth3 b₀) (0 + 1) := by
      funext j
      simp [G.wt, scaledCoordWeight, hDigitBound, hIndicatorEq]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : IsPlaneNorm dep), j)) =
        scaledCoordWeight (G.SignedDigitExpansion.depth3 b₀) 0 := by
      funext j
      simp [G.wt, scaledCoordWeight, hDigitBound]
    rw [e₁, e₀, UniformityBounds.scaled_coord_weight_eq_prefix_weight ho, UniformityBounds.scaled_coord_weight_eq_prefix_weight ho]
    exact staircase_succ_dominated _ 0
  obtain ⟨C, hCD, hCSpec⟩ := hIntermediate K hN a.F (K.indexedBlockRow (IsPlaneNorm dep)) (shearedCoordinateRows K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) weightedSections (fun v => a.mv (augmentedCoords v)) (fun v => pairedCoordinateShear K dep (augmentedCoords v))
    hloc (by simp) hWeightSum (fun v w h => by simpa [weightedSections, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [weightedSections]
      rw [abs_of_nonneg (by positivity)]
      omega)
    hRep hRepSpec (fun P => (hframe dep z z).2.2.2.2.1 P) hAugFrame
  have hZeroLe : logHouse (0 : A.CoordPolynomial) ≤ 3 * K.J := by
    have := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have hZeroNe : ∀ v, (0 : A.CoordPolynomial) ≠ ((weightedSections v : ℤ) : A.CoordPolynomial) := fun v h => by
    have h' : ((weightedSections v : ℤ) : A.CoordPolynomial) = 0 := h.symm
    exact hWeightNe v (by exact_mod_cast h')
  have hLogNonneg : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hValLe : logHouse (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.SubmodulesInCoordinateSpan l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.agreeOff I :=
      fun I => by linarith [(hN.coordinate_offset_bounds I).2, hN.xs2.2.2.2.2.2, div_pos hJPos (hN.prime_pow_real_pos 12)]
    have hb := UniformityBounds.logHouse_val_le house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [ValueContext.width_params_exist, if_pos hThreeXLe] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hQNatCastPos _)])
    have h₁ := (a.hMax2 l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left hJPos.le (by norm_num) hN.hundred_le_Q
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left hJPos.le hQPos
        (by simpa using hN.pow_mono2 (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.powerBound3
      have := hN.hundred_mul_pow_le_pow (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.hundred_le_Q]
    linarith
  have hLogNormLeJ : logNorm2 u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 hWitness hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have hSelf := UniformityBounds.shear_of_single_slot_update K hDigit hDigitUnique z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have hUpdate := UniformityBounds.shear_of_single_slot_update K hDigit hDigitUnique z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, UniformityBounds.val_zero2, add_neg_cancel])
  have hlhs : logHouse (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact hValLe
  have hZeroCase := hCSpec 0 hZeroLe hZeroNe
  rw [hSelf] at hZeroCase
  have hNegCase := hCSpec (-K.val (z l)) hlhs hValInRange
  rw [hUpdate] at hNegCase
  have hSplit : ∀ β, s β ≤ (0 : SignedDigitExpansion dep → ℝ≥0) β ∨
      Function.update z l 0 (G.SignedDigitExpansion.slot β) = (0 : ι → K.C → ℤ) (G.SignedDigitExpansion.slot β) := by
    intro β
    by_cases hβ : G.SignedDigitExpansion.slot β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have hStep := hStepCons K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ hSplit hNegCase
  have rk := hFirstCons K hN a.F (shearedCoordinateRows K dep z)
  have hFirstFrame := hFirstCons K hN a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hZeroFrame := hFirstCons K hN a.F (shearedCoordinateRows K dep 0)
  have hNegFrame := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at hNegFrame
  have hBack := rk.back (pairedCoordinateShear K dep z) (pairedCoordinateShear K dep (-z)) (K.indexedBlockRow (IsPlaneNorm dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.hAdapted9 z (hBoundTwo z hz)) ((hframe dep z z).2.2.1) hNegFrame hZeroCase
  have hDoubleLeInvLogPowFifty : (K.k : ℝ) * (2 * K.invLogPow 60) ≤ K.k * K.invLogPow 50 := by
    have h₁ := hN.hundred_mul_invLogPow_le (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.errorBound_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) hkPos8.le
  have hDoubleLeInvLogPowFiftyTwo : (K.k : ℝ) * (2 * K.invLogPow 60) ≤ K.k * K.invLogPow 52 := by
    have h₁ := hN.hundred_mul_invLogPow_le (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.errorBound_pos 60
    exact mul_le_mul_of_nonneg_left (by linarith) hkPos8.le
  have hTwoLeQPowTen : 2 ≤ K.Q ^ 10 := by
    have := hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := hWeightedDeg a hN shape K.k s 0 ((a.mv z)⁻¹ • C.eval2 0) hKPos hwk
    (hFirstFrame.mono _ _ _ _ _ _ _ _ hBack hDoubleLeInvLogPowFifty (by norm_num) hTwoLeQPowTen)
  rw [(mk.mv (a.mv z)⁻¹ (C.eval2 0) hZeroCase.1.1).1] at hHL
  have hce := hN.ceil_invLogPow_bounds
  obtain ⟨c, hc₁, hc₂, hMidLe⟩ := additionLawsExistIff.saturated_of_lift_base.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.invLogPow 4⌉₊)
    ((K.k : ℤ) * V.level2 s 0 b - ((K.k * ⌈K.invLogPow 4⌉₊ : ℕ) : ℤ)) hTwoLeK (neg_ne_zero.2 hWitness)
    (dvd_neg.2 hu) hWeightNe hValInRange (Nat.mul_pos hKPos hce.2.2.1)
  have hSumEq : ∑ v, A.D (a.mv (augmentedCoords v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [hSumEq] at hMidLe
  have hIntLowerLtC : (K.k : ℤ) * V.level2 s 0 b - (K.k : ℤ) * (⌈K.invLogPow 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hCLeIntUpper : c ≤ (K.k : ℤ) * V.level2 s 0 b := by
    push_cast at hc₂
    linarith
  have hLtC : (K.k : ℝ) * (V.level2 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.invLogPow 4⌉₊ : ℝ) < c := by
    exact_mod_cast hIntLowerLtC
  have hCLeRealUpper : (c : ℝ) ≤ (K.k : ℝ) * (V.level2 s 0 b : ℝ) := by exact_mod_cast hCLeIntUpper
  have hDiffBounds : -(⌈K.invLogPow 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.level2 s 0 b ∧
      (c : ℝ) / K.k - V.level2 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.level2 s 0 b = ((c : ℝ) - K.k * V.level2 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hkPos8]
      linarith
    · rw [div_le_iff₀ hkPos8]
      linarith
  have hAbsQuotientSubLe : |(c : ℝ) / K.k - V.level2 s 0 b| ≤ 2 * K.invLogPow 4 := by
    rw [abs_le]
    constructor <;> linarith [hDiffBounds.1, hDiffBounds.2, hce.2.1]
  have hw₁ := V.joinShiftedUnit s 0 b
  have hw₂ := V.joinShiftedUnit s 0 (b - g)
  have hCastEq : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have hShiftBound : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.level2 s 0 (b - g)| ≤
      5 * K.invLogPow 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [hCastEq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.one_le_invLogPow (i := 4) (by norm_num)
    constructor <;> linarith [hDiffBounds.1, hDiffBounds.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := hLinkedCons a hN shape K.k 2 z s 0 (C.eval2 0) c (V.level2 s 0 b) (2 * K.invLogPow 4) hKPos hInitial
    (rk.mono _ _ _ _ _ _ _ _ hZeroCase hDoubleLeInvLogPowFiftyTwo (by norm_num) le_rfl) hAbsQuotientSubLe
  have ts₂ := hLinkedCons a hN shape K.k 2 0 s 0 (C.eval2 (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.level2 s 0 (b - g)) (5 * K.invLogPow 4) hKPos hInitial
    (hZeroFrame.mono _ _ _ _ _ _ _ _ hStep hDoubleLeInvLogPowFiftyTwo (by norm_num) le_rfl) hShiftBound
  rw [hCastEq] at ts₂
  have hZeroAdmissible2 : a.IsAdmissibleExtension 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hLinkedAtZ := ((hLinkedStep a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInitial⟩).1
  have hLinkedAtZero := ((hLinkedStep a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hZeroAdmissible2, hInitial⟩).1
  have hSumsLeQPowNine : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (hInitialJoint a hN shape).2 _ _ _ _ _ _ _ hLinkedAtZ ts₁ hSumsLeQPowNine.1
  have hdTwoLe := (hInitialJoint a hN shape).2 _ _ _ _ _ _ _ ts₂ hLinkedAtZero hSumsLeQPowNine.2
  have hmid := UniformityBounds.mid_bound_of_weighted_degree hN (by exact_mod_cast hKPos) (hLenLe _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 hkPos8.le) hMidLe hHL hHighLe
    hN.nodes.2.2.2.2.2.1
  have hCostLe : (G₀ : ℝ) * logNorm2 u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul hGLe16 hLogNormLeJ hNonneg64 (mul_nonneg hQPos.le hN.eventually_lam_pos.le)
  have hd₁ := ValuedLattice.rel_le_dist4 (V.val ⟨z, s, 0, b⟩) ((C.eval2 0).step c)
  have hd₂ := ValuedLattice.rel_le_dist4 ((C.eval2 (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact UniformityBounds.total_length_le_of_split hN (additionLawsExistIff.len.degree_blockSum_ge _ _ _ _ _ huG) (additionLawsExistIff.len.degree_blockSum_ge _ _ _ _ _ huG)
    (hRelBound _ _) (hRelBound _ _) hmid hCostLe (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _) hd₁ hd₂
    dA hdTwoLe

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
