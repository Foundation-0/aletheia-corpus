/- Reading edition
Uses modulus stability of the right-hand profiles to bound a Gram pairing by the pairing
between the shifted gather plus low-digit partition and the digit-lifted gather up to an
inverse power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.ShearCouplingAndEntropyBounds
public import P.Zeta.T.TopModulusProfileSizeBounds
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.A.AffineLiftPartitionStability
public import P.ZeroEstimates.P.PolarAndStabilizerCoverEstimates
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitDecoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem gram_shifted_le_digit_lift : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      pairing2 (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c q X)) ≤ pairing2 (E.S.reduce2 (E.combinedOutput b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, hKappaSpec⟩ := ZetaTheory.ZeroDensityData2.dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := ShearCoupling.shear_coupling_and_log_card_bounds (L := L) κ
  obtain ⟨c₃, hN⟩ := ZetaTheory.ZeroDensityData2.norm_sum_gather_le (L := L) κ
  obtain ⟨c₄, hConstSpec⟩ := ExistenceBounds.size_params_top (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc hq hX htop hU
  classical
  haveI := E.w.toExt.isDense
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hOneLeZ (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.depth6 := hE.1
  set X' : ∀ i, SampleDomain → ResidueVector E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, SampleDomain → ResidueVector E.w.D E.top := fun i => E.liftWithHighMod r (D i) (H i) E.top
  set W : ∀ i, SampleDomain → ResidueVector E.w.D E.top := fun i => E.addLiftedResidues (D'' i) (X' i)
  set zFamily : SampleDomain → ∀ i, ResidueVector E.w.D (q i) := fun ω i => X' i ω
  set dFamily2 : SampleDomain → ι → ResidueVector E.w.D (E.P ^ r) := fun ω i => D i ω
  set hFamily : SampleDomain → ι → ResidueVector E.w.D (E.complementModulus r) := fun ω i => H i ω
  set wFamily : SampleDomain → ι → ResidueVector E.w.D E.top := fun ω i => W i ω
  set liftedDFamily : SampleDomain → ι → ResidueVector E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hZDHNondeg2, hZWNondeg, hVc, hres, hiv, hHZ, hVAux⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr hX htop hU
  have hZDHNondeg : Uniform2 (pair2 zFamily (pair2 dFamily2 hFamily)) := hZDHNondeg2
  have hZWNondeg2 : Uniform2 (pair2 zFamily wFamily) := hZWNondeg
  have hUc : Uniform2 (pair2 liftedDFamily zFamily) := hVc
  have hJX : E.jointlyNondegenerate X := Locality.nondegenerate_fst_of_pair (show Uniform2 (pair2 (fun ω (i : ι) => X i ω) (pair2 dFamily2 hFamily)) from hU)
  have hWNondeg : E.jointlyNondegenerate W := Locality.nondegenerate_snd_of_pair hZWNondeg2
  have hZNondeg : Uniform2 zFamily := Locality.nondegenerate_fst_of_pair hZDHNondeg
  have hDHNondeg : Uniform2 (pair2 dFamily2 hFamily) := Locality.nondegenerate_snd_of_pair hZDHNondeg
  have hDNondeg : Uniform2 dFamily2 := Locality.nondegenerate_fst_of_pair hDHNondeg
  have hLiftedDNondeg : Uniform2 liftedDFamily := Locality.nondegenerate_fst_of_pair hUc
  have hXAltCoordNondeg : ∀ i, Uniform2 (X' i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X')).1 hZNondeg).1 i
  have hWCoordNondeg : ∀ i, Uniform2 (W i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := W)).1 hWNondeg).1 i
  have hLiftedDCoordNondeg : ∀ i, Uniform2 (D'' i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := D'')).1 hLiftedDNondeg).1 i
  have hCAtTop : ∀ i, E.SizeParams m (c i) E.top := fun i =>
    hConstSpec E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have hTopCondition : ∀ _ : ι, E.AdmissibleModulus m r E.top := fun i => by
    refine SliceDecomposition.admissible_top_of_admissible E hr ?_
    have h1 := (hX i).1
    have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ hOneLeUpsilon) (htop i)
    linarith
  have e₁ := hKappaSpec E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc hCAtTop hq hX hTopCondition hJX hWNondeg hres
  have hShiftChainOfSpec : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  have hZFixesBX : AuxiliaryTheory.PrimeCoordinates.Invariant2 zFamily (E.combinedOutput b q X') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (hShiftChainOfSpec (hb i)) (hb i).2.2.2.2 (hXAltCoordNondeg i)).mono (fun o o' h => congrFun h i)
  have hBXInFixedPolar : InFixedPolar (E.combinedOutput b q X') := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (X' i) (hShiftChainOfSpec (hb i)) (hb i).2.2.2.2 (hXAltCoordNondeg i)
  have hWFixesCW : AuxiliaryTheory.PrimeCoordinates.Invariant2 wFamily (E.combinedOutput c (fun _ => E.top) W) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (hShiftChainOfSpec (hCAtTop i)) (hCAtTop i).2.2.2.2 (hWCoordNondeg i)).mono (fun o o' h => congrFun h i)
  have hNB : InFixedPolar (E.combinedOutput c (fun _ => E.top) W) := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (W i) (hShiftChainOfSpec (hCAtTop i)) (hCAtTop i).2.2.2.2 (hWCoordNondeg i)
  have hLiftedDEqOfDHEq : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.liftWithHighMod r (D i) (H i) E.top o j = E.liftWithHighMod r (D i) (H i) E.top o' j
    simp only [ZeroDensityData2.liftWithHighMod]
    rw [ModulusAssembly.upper_companion_eq E r (D i) o j, ModulusAssembly.upper_companion_eq E r (D i) o' j, h1, h2]
  have hDHFixesLiftedDTerm : AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 dFamily2 hFamily) (E.combinedOutput c (fun _ => E.top) D'') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (hShiftChainOfSpec (hCAtTop i)) (hCAtTop i).2.2.2.2 (hLiftedDCoordNondeg i)).mono (fun o o' h =>
        hLiftedDEqOfDHEq i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have hLiftedDTermInFixedPolar : InFixedPolar (E.combinedOutput c (fun _ => E.top) D'') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
      E.ℛ.outputNode (D'' i) (hShiftChainOfSpec (hCAtTop i)) (hCAtTop i).2.2.2.2 (hLiftedDCoordNondeg i)
  have hDLoc : AuxiliaryTheory.PrimeCoordinates.Loc dFamily2 := hDNondeg.1
  have hDHFixesPartitionD : AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 dFamily2 hFamily) (partitionValue E.w.W dFamily2) :=
    (AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer hDLoc).mono (fun o o' h => congrArg Prod.fst h)
  have hPartitionDInFixedPolar : InFixedPolar (partitionValue E.w.W dFamily2) := (ZeroEstimates.Field.Quantitative2.partition_element_output (h := E.w.toLocalExpansionData) hDLoc).outputNode
  have hZLoc : AuxiliaryTheory.PrimeCoordinates.Loc zFamily := hZNondeg.1
  have hPartitionZSpec : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W zFamily) := ZeroEstimates.Field.Quantitative2.partition_element_output hZLoc
  obtain ⟨u', hu', ho', hGradingAux, hUpperTails2⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hZDHNondeg (1 : ℝ≥0)
  obtain ⟨u'', hu'', hOBound, hGradingAux2, hUpperTails⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hZWNondeg2 (1 : ℝ≥0)
  simp only [one_smul] at ho' hGradingAux hUpperTails2 hOBound hUpperTails
  have hKA : Filtration2.CancelsOnSteps (partitionValue E.w.W zFamily) u' (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) :=
    ho'.compatible_box (hGradingAux _ hZFixesBX) (hUpperTails2 _ hPartitionDInFixedPolar hDHFixesPartitionD)
  have hLiftedDCancelsOnSteps : Filtration2.CancelsOnSteps (partitionValue E.w.W zFamily) u' (E.combinedOutput c (fun _ => E.top) D'') := hUpperTails2 _ hLiftedDTermInFixedPolar hDHFixesLiftedDTerm
  have hWCancelsOnSteps : Filtration2.CancelsOnSteps (partitionValue E.w.W zFamily) u'' (E.combinedOutput c (fun _ => E.top) W) := hUpperTails _ hNB hWFixesCW
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have hLiftedDWComparison := ZetaTheory.RealizationSystem.dist_gather_box_sum_affine_le E.ℛ (a := c) (X := D'') (X' := W) (Z := zFamily) hν (by omega)
    (fun i => hShiftChainOfSpec (hCAtTop i)) (fun i => (hCAtTop i).2.2.2.2) (fun i => (hCAtTop i).2.2.2.2) hUc hWCoordNondeg
    (by rw [AuxiliaryTheory.PrimeCoordinates.Uniform2.H hZNondeg]; exact hHZ) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => lift2 (E.w.galoisConjugateBasis 1) (z i)) hiv
  have hHeightTransfer := ZetaTheory.ImportedHeightTransferSite.gram_reduce_le_add_norm_mul_dist E.S hPartitionZSpec hu' hu'' ho' hOBound hKA hLiftedDCancelsOnSteps hWCancelsOnSteps hLiftedDWComparison
  have hZIndepD : AuxiliaryTheory.PrimeCoordinates.Indep zFamily dFamily2 :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hZDHNondeg).mono (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _)
      (AuxiliaryTheory.PrimeCoordinates.Locality.fst_factors_through_pair _ _)
  have hGramBXPartitionDZero : pairing2 (E.combinedOutput b q X') (partitionValue E.w.W dFamily2) = 0 := (gram_pair_of_indep_fixed hZIndepD hZFixesBX).2
  have hnA : norm2 (E.combinedOutput b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb hXAltCoordNondeg
  have hPartitionDNormSqBound : norm2 (partitionValue E.w.W dFamily2) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [ZetaTheory.ZeroDensityData2.norm_partition_sq_eq_log_card E dFamily2 hDNondeg]; exact hVAux
  have hnα : norm2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) ≤ E.Z ^ (κ + 3) := by
    have hsq := normOf_box_sq (E.combinedOutput b q X') (partitionValue E.w.W dFamily2)
    rw [hGramBXPartitionDZero] at hsq
    have h0 : 0 ≤ norm2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) := dist_nonneg
    have hBXNormNonneg : 0 ≤ norm2 (E.combinedOutput b q X') := dist_nonneg
    have hA2 : norm2 (E.combinedOutput b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc norm2 (E.combinedOutput b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ hBXNormNonneg hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ hOneLeZ (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ hOneLeZ (by omega)
    have hTwoZPowLeSq : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.hundred_le]
    have hle : norm2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have hAbsUpperBound := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2)) (E.S.reduce2 (E.combinedOutput c q X))
    (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) W)))).2
  rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict] at hAbsUpperBound
  have hm1 : norm2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) *
      dist (E.S.reduce2 (E.combinedOutput c q X)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := ModulusAssembly.err_mul_T_sq_le_inv_Z_pow E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (by positivity)
  have hSumNormMulErrorBound : norm2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ hZPos.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have hInvZLeQuarter : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hundred_le])
    have hInvZPowPos : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZPos k)
    have hZInvNonneg : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 hZPos.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 hInvZPowPos.le
    nlinarith
  have key : pairing2 (E.S.reduce2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2)) (E.S.reduce2 (E.combinedOutput c q X)) ≤
      pairing2 (E.S.reduce2 (E.combinedOutput b q X' ⊞₂ partitionValue E.w.W dFamily2)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end ZetaTheory.ZeroDensityData2.DigitDecoupling

end
