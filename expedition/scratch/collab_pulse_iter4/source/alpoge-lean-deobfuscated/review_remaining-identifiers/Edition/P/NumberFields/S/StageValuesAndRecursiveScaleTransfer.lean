/- Reading edition
Bounds changes in constrained values through local submodule approximations, constructs
paired processes by unit row scaling and establishes evaluation and recursive scale
reductions.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E.InfiniteDepthScaling (hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem constrained_value_sub_dist_le {A : LocalExpansionData} {c : ℝ} (hL : BoxEstimates A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.bracket2 q).relativeVolume p = 0) {T T' : A.M.Sub Unit} (hIndexWeightEq : A.indexWeight T' = A.indexWeight T) :
    A.constrainedValue q p T - Real.log (q : ℕ) * (√(ValuedLattice.dist2 T T') * dist p IntegrableChain.o) ≤ A.constrainedValue q p T' := by
  have h := (hL.twist.distBound2 q p p hp hp).2.2 T T'
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 hLogBound28
  rw [mul_sub] at hb
  simp only [LocalExpansionData.constrainedValue, hIndexWeightEq]
  linarith

private theorem log_mul_sqrt_mul_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hN : K.Admissible6) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.invLogPow 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.prime_pow_real_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQPowSplit : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hQPowEightNe := (hN.prime_pow_real_pos 8).ne'
  have hQPowSevenNe := (hN.prime_pow_real_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg hLogBound28 hr0) (by have := hN.prime_pow_real_pos 15; positivity)
    _ = K.invLogPow 7 * K.J := by
        rw [ValueContext.invLogPow, ValueContext.lam, hQPowSplit]
        field_simp

private theorem dist_le_of_common_local_approx (slotDegree : LocalApproximationLatticeLaws) {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hN : K.Admissible6)
    (hS : RectangleRepresentation K dep τ) {T T' : A.M.Sub Unit} {U : LocalSubmoduleFamily K dep}
    (h : a.HasLocalSubmoduleApproximation T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.HasLocalSubmoduleApproximation T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    ValuedLattice.dist2 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_mul_pow_le_pow_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (slotDegree a hN hS).2 T T' U _ _ 3 3 h h' hc
  have hPowLe84 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 32) (hN.pow_mono2 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.hundred_mul_div_pow_le zero_le_one (by norm_num)
  have hRecipQPowLe : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.prime_pow_real_pos 30) (hN.pow_mono2 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.prime_pow_real_pos 32)).le
  linarith

private theorem sum_inv_log_errors_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hN : K.Admissible6) :
    K.invLogPow 4 * K.J + K.invLogPow 7 * K.J + K.invLogPow 10 * K.J ≤ K.invLogPow 2 * K.J := by
  have h1 := hN.errorBound_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.errorBound_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.hundred_mul_invLogPow_le (i := 2) (j := 4) (by norm_num)
  have h4 := hN.errorBound_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.invLogPow 4 + K.invLogPow 7 + K.invLogPow 10 ≤ K.invLogPow 2 by linarith)
    hN.j_pos.le
  rw [add_mul, add_mul] at h
  exact h

theorem stage_value_lower_bound_reduction : StageValueLowerBoundReduction := by
  intro _ slotDegree auxParam A n ι _ _ K dep τ a hN hS V z x hz hx hExtra
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.additionLawsExistIff
  set l := V.level2 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have hConstrLower : -(K.invLogPow 4 * K.J) ≤ A.constrainedValue a.q a.Λ T₀ := V.hFlat8 _ _ _ hb
  have hadm : ∀ w, a.IsAdmissibleExtension w → HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have hZeroAdm : a.IsAdmissibleExtension 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := auxParam a hN hS V
  have hTransferZero : ∀ T, A.actOnSub (a.mv 0) T = T := fun T => by
    rw [a.actOn_zero]
    exact A.act2.one Unit T
  have hT0Prop : A.Generated T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 (hadm 0 hZeroAdm))).1.1
    rwa [hTransferZero] at this
  have hinv : ∀ g : finiteRenamingGroup, A.constrainedValue a.q (g • a.Λ) (A.actOnSub g T₀) = A.constrainedValue a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ hT0Prop
  have hIndexWeightEq : ∀ g : finiteRenamingGroup, A.indexWeight (A.actOnSub g T₀) = A.indexWeight T₀ := fun g => A.deg_action_of_generated g hT0Prop
  have hvol : ∀ g : finiteRenamingGroup, (A.bracket2 a.q).relativeVolume (g • a.Λ) = 0 :=
    fun g => (A.height_smul_origin_fixed a.q g a.Λ).1.trans a.volume3
  have hsum := sum_inv_log_errors_le hN
  have hIndexJ := hN.j_pos
  have hErrorSevenPos := hN.errorBound_pos 7
  have hErrorTenPos := hN.errorBound_pos 10
  have hProdPos := mul_pos hErrorTenPos hIndexJ
  change -(K.invLogPow 2 * K.J) ≤ A.constrainedValue a.q (a.mv z • a.Λ) (A.actOnSub (a.mv x.y) T₀)
  rcases hExtra with hy | ⟨hy, hst⟩ | ⟨hZNonneg3, hSmall44⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, hTransferZero]
    have hOneLe73 := (hv1 (a.mv z) z x.s x.t l hW (a.hAdapted9 z (hadm z hz))).2 hst
    have hStepZero := (hv1 (a.mv 0) 0 x.s x.t l hW (a.hAdapted9 0 (hadm 0 hZeroAdm))).2 hst
    rw [hTransferZero] at hStepZero
    have hd : ValuedLattice.dist2 (A.actOnSub (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      dist_le_of_common_local_approx slotDegree a hN hS hOneLe73 hStepZero
    have hc := constrained_value_sub_dist_le hL (hvol (a.mv z)) (T := A.actOnSub (a.mv z) T₀) (T' := T₀)
      (hIndexWeightEq (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) IntegrableChain.o = dist a.Λ IntegrableChain.o := by
      calc dist (a.mv z • a.Λ) IntegrableChain.o = dist (a.mv z • a.Λ) (a.mv z • (IntegrableChain.o : A.X a.q)) := by
            rw [(A.height_smul_origin_fixed a.q (a.mv z) IntegrableChain.o).2]
        _ = dist a.Λ IntegrableChain.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) IntegrableChain.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.distBound2
    have hm : Real.log (a.q : ℕ) * (√(ValuedLattice.dist2 (A.actOnSub (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) IntegrableChain.o) ≤ K.invLogPow 7 * K.J := log_mul_sqrt_mul_le hN hd dist_nonneg hlip
    clear hv1 hOneLe73 hStepZero hlip hdist hinv hIndexWeightEq hvol hTransferZero hT0Prop
    linarith
  · rw [hZNonneg3, a.actOn_zero, one_smul]
    obtain ⟨h, hSmallMove, hoff⟩ := a.small x.y hSmall44
    have hOffFst := (hv1 h x.y x.s x.t l hW hoff).1
    have hAdmFst := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.hAdapted9 x.y (hadm _ hxa))).1
    have hd : ValuedLattice.dist2 (A.actOnSub h T₀) (A.actOnSub (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      dist_le_of_common_local_approx slotDegree a hN hS hOffFst hAdmFst
    have hc := constrained_value_sub_dist_le hL a.volume3 (T := A.actOnSub h T₀) (T' := A.actOnSub (a.mv x.y) T₀)
      ((hIndexWeightEq (a.mv x.y)).trans (hIndexWeightEq h).symm)
    have hm := log_mul_sqrt_mul_le hN hd dist_nonneg a.distBound2
    have hTwistFst := (hL.twist.distBound2 a.q a.Λ (h • a.Λ) a.volume3 (hvol h)).1 (A.actOnSub h T₀)
    rw [hinv, dist_comm] at hTwistFst
    have hTransferLower := (abs_le.1 hTwistFst).1
    clear hv1 hOffFst hAdmFst hoff hinv hIndexWeightEq hvol hTransferZero hT0Prop hTwistFst
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

namespace EvaluationInput

theorem val_int_mul {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.CoordPolynomial) * K.val f := by
  simp only [ValueContext.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem scaled_bound_le {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hQCastPos : (0 : ℝ) < (Q' : ℝ) := (hK.prime_pow_real_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.j_pos (hK.prime_pow_real_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hQCastPos).2 h).trans (div_le_div_of_nonneg_left hK.j_pos.le (hK.prime_pow_real_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.hundred_mul_div_pow_le hK.j_pos.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end EvaluationInput

theorem evaluation_input_reduction : constantValuationStatement := by
  classical
  intro A T K a Q' M embedding y e hK hQ hM hι hV
  have hN := hK.num
  have hQNatCastPos : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hLogBound28 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.coeffRepresentation (Fin embedding.length × T.ι) (fun p => y (embedding.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hM hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ embedding then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ embedding, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + logHouse (y v l)) := by
    intro v hWitness l
    have hs := (List.mem_iff_get.1 hWitness).choose_spec
    have := hc' ((List.mem_iff_get.1 hWitness).choose, l)
    simp only [hs] at this
    simp only [d, hWitness, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := EvaluationInput.scaled_bound_le hN hQ hQNatCastPos (e v l) (hV.adm v l).2
    by_cases hWitness : v ∈ embedding
    · exact ((hd v hWitness l).2.2 I).trans hx
    · simp only [d, hWitness, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.SubmodulesInCoordinateSpan l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.hMax2 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_pos.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.SubmodulesInCoordinateSpan l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 hLogBound28
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hWitness => ?_, fun v hWitness l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hQNatCastPos.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.SubmodulesInCoordinateSpan l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hQNatCastPos.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.SubmodulesInCoordinateSpan l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hWitness : v ∈ embedding
      · exact (hd v hWitness l).2.1 hy
      · funext I
        simp only [d, hWitness, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hWitness
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hWitness l).1
    rw [EvaluationInput.val_int_mul, ← h1]
    push_cast
    ring

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ScaledShearNondegeneracyAndTranslation

variable {ι : Type} {dep : ι → ℕ}

def pairedRowScale {R : Type} [One R] (u : ι → R) : IsPlaneNorm dep → R
  | (_, false) => 1
  | (β, true) => u (G.SignedDigitExpansion.slot β)

theorem is_unit_paired_row_scale {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : IsPlaneNorm dep) :
    IsUnit (pairedRowScale u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem isFrame_row_scale {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (ResidueClosureWittVectors p))
    (c : σ → ResidueClosureWittVectors p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame2 w) :
    IsFrame2 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame2
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end ScaledShearNondegeneracyAndTranslation

open ScaledShearNondegeneracyAndTranslation in
theorem paired_process_existence_reduction : pairedProcessReduction := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => pairedRowScale u α * P.2 (K.indexedBlockRow (IsPlaneNorm dep) α l),
    isFrame_row_scale _ _ (is_unit_paired_row_scale hu) (((hR K).1 (IsPlaneNorm dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.survives dep y fun α l => pairedRowScale u α * P.2 (K.indexedBlockRow (IsPlaneNorm dep) α l)) =
      Matrix.of fun α l => pairedRowScale u α * P.2 (shearedCoordinateRows K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.survives, shearedCoordinateRows, pairedRowScale, ← hy]
      ring
    · rfl
  simp only [stageSubmodule2, exponent_arith_bound, IntervalDimensionModel.point2, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).spanningFamily.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (is_unit_paired_row_scale hu))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

private theorem large_product_lower_bounds {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have hOneLeQ : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have hQPowHundredPos : 0 < Q ^ 100 := by positivity
  have hVLeQPowMulV : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ hQPowHundredPos
  have hQPowLeQPowMulV : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have hQLeQPowHundred : Q ≤ Q ^ 100 := le_self_pow hOneLeQ (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right hOneLeQ (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have hRPowLeProduct : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem scale_bounds_of_mul_le {J u v x z : ℝ} (hu : 0 < u) (hWitness : v ≤ u ^ 4) (hIndexJ : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have hUPowFourPos : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ hUPowFourPos).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ hUPowFourPos, mul_comm J]
    exact mul_le_mul_of_nonneg_right hWitness hIndexJ
  exact ⟨hx, by linarith, h1⟩

private theorem dyadic_rescaling_bounds {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (hzLower2 : 8 * x * u ^ 4 ≤ z) (hzLeW : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have hZNonneg3 : 0 ≤ z := le_trans (by positivity) hzLower2
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg hZNonneg3 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem recursive_scale_transfer_reduction : sizeGridBoundsReduction := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, hnLeQ, hV, hUt⟩ := hP.Q_lower_bound
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨hIndexJ, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, hLogQUpper, hRAddOneLeU⟩ := large_product_lower_bounds hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, hWeightBound⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hVLeUReal : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hEightLeVReal : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hnLeUReal : (n : ℝ) ≤ U := by exact_mod_cast hnLeQ.trans hLogQUpper
  have hRAddOneLeUReal : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hRAddOneLeU
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have hOneLeT : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have hOneLe73 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ hOneLeT
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := hVLeUReal.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.Lifting6.levelParameter2 n * 530 := by
    unfold E.Lifting6.levelParameter2
    omega
  have hTPowFourLeJ : t ^ 4 ≤ J := (pow_le_pow_right₀ hOneLeT hK).trans hKW
  have hHundredUPowFiveLeT : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have hTLeTSq : t ≤ t ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hHundredUPowFiveTSqLeJ : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (hHundredUPowFiveLeT.trans hTLeTSq) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := hTPowFourLeJ
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hHundredUPowFiveTSqLeJ
  have hJLeVMulJ : J ≤ V * J := le_mul_of_one_le_left hJNonneg (by linarith)
  have hUTSqLeUPowFiveTSq : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have hUPowFourTSqLeUPowFiveTSq : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have hUPowFourTSqNonneg : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [auxiliarySizes, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact scale_bounds_of_mul_le hu0 hV4 hJNonneg le_rfl (by linarith)
    · exact scale_bounds_of_mul_le hu0 hV4 hJNonneg (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ hOneLe73 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := dyadic_rescaling_bounds (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact scale_bounds_of_mul_le hu0 hV4 hJNonneg h1 h2
  · have hcard : (auxiliarySizes p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold auxiliarySizes
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => LiftParameters.preliminary_hypotheses (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ hOneLe73 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul hRAddOneLeU hp₂
      omega
    have hCardUpper : ((auxiliarySizes p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have hHundredNCardBound : 100 * (n : ℝ) * (auxiliarySizes p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) hCardUpper (Nat.cast_nonneg _) (by positivity)
    have hULeUPowSix : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have hPowLe84 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have hTLeTCube : t ≤ t ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end
