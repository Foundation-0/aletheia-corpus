/- Reading edition
For fine window partitions with small δ, bounds the generic fiber distance of the
partition cone filtration, and bounds its gram pairing below by minus the profile masses
minus δ.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.B.BoundedFunctionsAndLogIntegration
public import P.AuxiliaryBounds.L.LayerProfileNormComputations
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.AuxiliaryBounds.I.InterpolatedDecreasingProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem exists_delta_fiber_dist_le (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((partitionConeFiltration S n N' U A C E₁ E₂).eval2 (embed2 (K := PrimeFieldClosure p) p s)) (pairedCone S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (A - C) (A - C)) + δ := by
  obtain ⟨boundA, hBA⟩ := hA.2.1
  have hMeasNonneg : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * boundA + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' hDeltaNonneg10 hDeltaLeMin ι _ U hU s
  have hDeltaLeOne : δ' ≤ 1 := hDeltaLeMin.trans (min_le_left _ _)
  have hDeltaMul := (le_div_iff₀ hD).1 (hDeltaLeMin.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  obtain ⟨hMeasSet, hUAux, hUc, -, hURest⟩ := hU
  have hφ := correctedLowerProfile_decreasing hC hMeasSet hUAux hpos hUc hAC
  have hCutBound := (cone_family_properties S hW hN' hE hMeasSet hUAux hUI (cellSlope n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := profile_reconstruct_eq (n := n) hUAux hpos hUc hAC
  have e1 : (fun m μ => tailProfile n U (cellSlope n U A C) (correctedLowerProfile n U A C) m μ + weightedIndicatorSum2 U (cellSlope n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U (cellSlope n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => tailProfile n U (cellSlope n U A C) (correctedLowerProfile n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold partitionConeFiltration
  rw [hCutBound, e1, e2]
  have htm : ∀ m, Measurable (weightedIndicatorSum2 U (cellSlope n U A C) m) := measurable_weightedIndicatorSum hMeasSet _
  have hWeightLeDiff : ∀ m μ, weightedIndicatorSum2 U (cellSlope n U A C) m μ ≤ A m μ - C m μ := weightedIndicatorSum_le_diff hUAux hpos
  have hWeightZeroOut : ∀ m μ, μ ∉ admissibleInterval p → weightedIndicatorSum2 U (cellSlope n U A C) m μ = 0 :=
    fun m μ hμ => weightedIndicatorSum_eq_zero _ m fun i hi => hμ (hUI i hi)
  have hWeightZeroHigh : ∀ m, n ≤ m → weightedIndicatorSum2 U (cellSlope n U A C) m = 0 := fun m hm => by
    funext μ
    simp [weightedIndicatorSum2, hγ m hm]
  have hA' := fiberCardBounds.isDecreasingProfile_interpolate hA hC hAC htm hWeightLeDiff hWeightZeroOut hWeightZeroHigh (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := fiberCardBounds.isDecreasingProfile_interpolate hA hC hAC htm hWeightLeDiff hWeightZeroOut hWeightZeroHigh hu1
  have hd := dist_sq_shiftedStep_eq S hA' hC' hA hC hE s
  have hCutIntegrable : ∀ {a : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n a → ∀ i, LogIntegration.IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (a i) μ : ℝ)) :=
    fun ha i => LogIntegration.bounded_measurable_cut_weight (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have hDiffIntegrable : ∀ i, LogIntegration.IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p ((A - C) i) μ : ℝ)) :=
    fun i => LogIntegration.bounded_measurable_cut_weight ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have hCoeffBound15 : ∀ i < n, weightDistSq p (ZeroEstimates.cut2 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U (cellSlope n U A C) m μ) i))
        (ZeroEstimates.cut2 p (A i)) +
      weightDistSq p (ZeroEstimates.cut2 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) m μ) i))
        (ZeroEstimates.cut2 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * weightInner p (ZeroEstimates.cut2 p ((A - C) i)) (ZeroEstimates.cut2 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ := by
    intro i hi
    have hAInt := fiberCardBounds.isBoundedMeasurable_sq ((hCutIntegrable hA' i).sub2 (hCutIntegrable hA i))
    have hCInt := fiberCardBounds.isBoundedMeasurable_sq ((hCutIntegrable hC' i).sub2 (hCutIntegrable hC i))
    have hSqBound := ((hDiffIntegrable i).mul (hDiffIntegrable i)).const_mul2 (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have hConstIntegrable : LogIntegration.IsBoundedMeasurable (fun _ : ℝ => δ' * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [weightDistSq, weightInner]
    rw [LogIntegration.integral_sub_logMeasure hAInt hCInt]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((ZeroEstimates.cut2 p ((A - C) i) μ : ℝ) * (ZeroEstimates.cut2 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2)) ∂logMeasure p := by
          refine integral_mono (hAInt.add hCInt).integrable2 (hSqBound.add hConstIntegrable).integrable2 fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ admissibleInterval p
          · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (mem_window_bounds hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (cellSlope n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold cellSlope
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have hUIx := hUI j hx
                have hx0 := hpos j x hx
                have ho := hURest (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [windowProfileFamily, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem hUIx] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x hUIx).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have hDiffLeDelta : ((A i μ : ℝ) - C i μ) - (cellSlope n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (weightedIndicatorSum2 U (cellSlope n U A C) i μ : ℝ) = (cellSlope n U A C i j : ℝ) * μ := by
              rw [weightedIndicatorSum_of_mem hUAux _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have hWeightLe : (weightedIndicatorSum2 U (cellSlope n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (hWeightLeDiff i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := fiberCardBounds.sq_error_le_of_close (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (weightedIndicatorSum2 U (cellSlope n U A C) i μ : ℝ)) (μ := μ) (B := boundA) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) hWeightLe (by rw [ht]; exact hDiffLeDelta) hDeltaNonneg10.le hDeltaLeOne hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((weightedIndicatorSum2 U (cellSlope n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add hSqBound.integrable2 hConstIntegrable.integrable2, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ blockMinGram p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (pairedCone S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * weightedIndicatorSum2 U (cellSlope n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * weightedIndicatorSum2 U (cellSlope n U A C) m μ) E₁ E₂ s)
      (pairedCone S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * blockMinGram p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold logDistanceSq2 blockMinGram
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          weightInner p (ZeroEstimates.cut2 p ((A - C) i)) (ZeroEstimates.cut2 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => hCoeffBound15 i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p ((A - C) i)) (ZeroEstimates.cut2 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * boundA + (p : ℝ) ^ 2) * (logMeasure p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * blockMinGram p n (A - C) (A - C))
  have hInvCardNonneg : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have hBoundNonneg : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * blockMinGram p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg hBoundNonneg two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * blockMinGram p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * blockMinGram p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * blockMinGram p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg hInvCardNonneg (Real.sqrt_nonneg (2 * blockMinGram p n (A - C) (A - C)))) hδ.le]

theorem exists_delta_gram_ge_neg_mass (hW : StandardWindowConventions) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : IsDecreasingProfile n A)
    (hC : IsDecreasingProfile n C) (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : Uniform2 (pair2 E₁ E₂))
    (upperWeights reduceMap ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, IsDecreasingProfile n (upperWeights j)) (hLowerWeights : ∀ j, IsDecreasingProfile n (reduceMap j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ)
    (hLowerAddRhoLeUpper : ∀ j m, ∀ μ ∈ admissibleInterval p, C m μ < A m μ → reduceMap j m μ + ρ j m μ ≤ upperWeights j m μ)
    (hRhoCases : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleInterval p, ρ j m μ ≤ t ∧ t ≤ upperWeights j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleInterval p, reduceMap j m μ ≤ upperWeights j m μ ∧ upperWeights j (m + 1) μ ≤ reduceMap j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U →
      ∀ B : SignedDigitExpansion, -mass2 p n A - mass2 p n C - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) (partitionConeFiltration S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' hDeltaNonneg10 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := fineWindowPartition_props (A := A) (C := C) (n := n) hU
  have hφ := correctedLowerProfile_decreasing hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have hPointwise : ∀ (a c : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → IsDecreasingProfile n c → ∀ w : OnePoint (ZMod p),
      -(mass2 p n a + mass2 p n c) ≤ pairing2 (pairedCone S n a c E₁ E₂ w) (B.neg2 W) := by
    intro a c ha hc w
    rw [ZeroEstimates.Cone.SaturatedFiltration.shiftedStep_eq_shearPair]
    have := neg_mass_sum_le_gram_cone S (ZeroEstimates.Cone.SaturatedFiltration.isDecreasingProfile_pair ha hc) (ZeroEstimates.Cone.SaturatedFiltration.nondegenerate_shearPair hE w) B
    simpa [Fin.sum_univ_two] using this
  have hIndicatorBound : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, indicatorWeight V μ ≤ b) → ∀ m, m < n →
      -(mass2 p n (prefixProfile (m + 1) (indicatorWeight V)) + mass2 p n (prefixProfile m (indicatorWeight V))) ≤
        pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) (averagedProjectiveFiltration S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (indicatorWeight V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : IsDecreasingProfile n (prefixProfile (m + 1) (indicatorWeight V)) := fiberCardBounds.isDecreasingProfile_truncatedRamp (by omega) hgm hb
    have hc : IsDecreasingProfile n (prefixProfile m (indicatorWeight V)) := fiberCardBounds.isDecreasingProfile_truncatedRamp (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold averagedProjectiveFiltration
    rw [inner_smul_right2]
    have hg := sum_gram_le_constant_lift N' (fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight V)) (prefixProfile m (indicatorWeight V)) E₁ E₂ v) (B.neg2 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => hPointwise _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold partitionConeFiltration coneFamily
  set γ := cellSlope n U A C with hGammaDef2
  set φ := correctedLowerProfile n U A C with hPhiEq4
  choose lo hLoNonneg hLogSumLeU using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, indicatorWeight (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [indicatorWeight, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hLogSumLeU i hμ).2
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  have hSumEq2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (mass2 p n (prefixProfile (q.1 + 1) (indicatorWeight (U q.2))) + mass2 p n (prefixProfile q.1 (indicatorWeight (U q.2)))) +
      (mass2 p n φ + mass2 p n φ) ≤ mass2 p n A + mass2 p n C := by
    have hCutIndicator : ∀ i, ZeroEstimates.cut2 p (indicatorWeight (U i)) = indicatorWeight (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [ZeroEstimates.cut2, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, h2, indicatorWeight, Set.indicator_of_notMem hμ]
    have hSumIte : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have hAdmIndicator : ∀ i, isAdmissibleWeight p (indicatorWeight (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨boundA, hBA⟩ := hA.2.1
    have hWeightLeA : ∀ m μ, weightedIndicatorSum2 U γ m μ ≤ A m μ := fun m μ =>
      (weightedIndicatorSum_le_diff (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have hAdmWeight : ∀ m, isAdmissibleWeight p (weightedIndicatorSum2 U γ m) := fun m =>
      ⟨measurable_weightedIndicatorSum hU.1 γ m, ⟨boundA, by rintro _ ⟨x, -, rfl⟩; exact (hWeightLeA m x).trans (hBA m x)⟩⟩
    have hMassScale : ∀ i k, k ≤ n → mass2 p n (prefixProfile k (indicatorWeight (U i))) = k * weightMass p (indicatorWeight (U i)) := by
      intro i k hk
      unfold mass2
      rw [← hSumIte k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold prefixProfile
      split_ifs
      · rw [hCutIndicator i]
      · simp [ZeroEstimates.cut2, weightMass]
    have hLogIntLinear : ∀ m, weightMass p (weightedIndicatorSum2 U γ m) = ∑ i, (γ m i : ℝ) * weightMass p (indicatorWeight (U i)) := by
      intro m
      unfold weightMass weightedIndicatorSum2
      push_cast
      rw [integral_finsetSum _ fun i _ => (integrable_admissibleWeight (hAdmIndicator i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hSumEq : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (mass2 p n (prefixProfile (q.1 + 1) (indicatorWeight (U q.2))) + mass2 p n (prefixProfile q.1 (indicatorWeight (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * weightMass p (weightedIndicatorSum2 U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [hLogIntLinear, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMassScale i (m + 1) (by omega), hMassScale i m (by omega)]
      push_cast
      ring
    have hLogIntSplit : ∀ j, weightMass p (ZeroEstimates.cut2 p (C j)) = weightMass p (ZeroEstimates.cut2 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (weightedIndicatorSum2 U γ m) := by
      intro j
      have hCoeffBound15 : ∀ μ, (ZeroEstimates.cut2 p (C j) μ : ℝ) =
          ZeroEstimates.cut2 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (weightedIndicatorSum2 U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ admissibleInterval p
        · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
          rw [← profile_reconstruct_eq (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [tailProfile, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, weightedIndicatorSum_eq_zero _ _ hμ']
      unfold weightMass
      simp_rw [hCoeffBound15]
      rw [integral_add (integrable_admissibleWeight (fiberCardBounds.admissible_cut_out hφ j))
          (integrable_finsetSum _ fun m _ => integrable_admissibleWeight (hAdmWeight m)),
        integral_finsetSum _ fun m _ => integrable_admissibleWeight (hAdmWeight m)]
    have hLogIntAdd : ∀ j, weightMass p (ZeroEstimates.cut2 p (C j)) + weightMass p (weightedIndicatorSum2 U γ j) ≤ weightMass p (ZeroEstimates.cut2 p (A j)) := by
      intro j
      unfold weightMass
      rw [← integral_add (integrable_admissibleWeight (fiberCardBounds.admissible_cut_out hC j)) (integrable_admissibleWeight (hAdmWeight j))]
      refine integral_mono ((integrable_admissibleWeight (fiberCardBounds.admissible_cut_out hC j)).add (integrable_admissibleWeight (hAdmWeight j)))
        (integrable_admissibleWeight (fiberCardBounds.admissible_cut_out hA j)) fun μ => ?_
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        have h1 := weightedIndicatorSum_le_diff (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + weightedIndicatorSum2 U γ j μ ≤ A j μ :=
          calc C j μ + weightedIndicatorSum2 U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, weightedIndicatorSum_eq_zero _ _ hμ']
    have hSwapSum : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), weightMass p (weightedIndicatorSum2 U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (weightedIndicatorSum2 U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => hSumIte m (Finset.mem_range.1 hm).le _
    have hMassPhi : mass2 p n φ = mass2 p n C - ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (weightedIndicatorSum2 U γ m) := by
      unfold mass2
      rw [← hSwapSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hLogIntSplit j]; ring
    have hMassLe : mass2 p n C + ∑ m ∈ Finset.range n, weightMass p (weightedIndicatorSum2 U γ m) ≤ mass2 p n A := by
      unfold mass2
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hLogIntAdd j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * weightMass p (weightedIndicatorSum2 U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * weightMass p (weightedIndicatorSum2 U γ m) +
          ∑ m ∈ Finset.range n, weightMass p (weightedIndicatorSum2 U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [hSumEq, hsplit, hMassPhi]
    linarith
  have h1 := inner_box_left_of_compatible (ProjectiveFiltration.constantLift _ (B.neg2 W))
    (coneSum (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂)
    (ProjectiveFiltration.constantLift _ (pairedCone S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := sum_inner_le_inner_finset_box_sum (ProjectiveFiltration.constantLift _ (B.neg2 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂
  simp only [inner_smul_right2] at h2
  rw [ProjectiveFiltration.gram_constantLift] at h1
  have h3 := hPointwise φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [inner_comm] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(mass2 p n (prefixProfile (q.1 + 1) (indicatorWeight (U q.2))) + mass2 p n (prefixProfile q.1 (indicatorWeight (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) (averagedProjectiveFiltration S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (hIndicatorBound (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end ZeroEstimates.Cone.WindowPartition
