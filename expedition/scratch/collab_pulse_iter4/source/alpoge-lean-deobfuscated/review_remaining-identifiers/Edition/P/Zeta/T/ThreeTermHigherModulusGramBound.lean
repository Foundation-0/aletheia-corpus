/- Reading edition
Proves an asymptotic three-term Gram comparison inequality for transferred gathered
profile sums when the second variable carries a higher modulus factor and the profile
roles are swapped between the two main variables.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.L.LowDigitResidueCoupling
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.A.AffineLiftPartitionStability
public import P.ZeroEstimates.P.PolarAndStabilizerCoverEstimates
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ThreeTermModulusSwap
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem restrictedStabilizer : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : GaloisWeightFamily L) (a b : ν → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (V : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.SizeParams m a₁ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m a₀ (E.P ^ e * E.Υ ^ 4) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.SizeParams m (a z) (E.P ^ e)) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, V ω, fun z => T z ω)) →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ V ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T))
               (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤
        pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ V ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ V ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := ZetaTheory.ZeroDensityData2.norm_sum_gather_le (L := L) κ
  obtain ⟨c₂, hR⟩ := ZetaTheory.ZeroDensityData2.norm_gather_sq_le (L := L)
  obtain ⟨c₃, hW⟩ := ZetaTheory.ZeroDensityData2.nat_add_lift_and_low_digits_error_le (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr hEParam ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 hSAux hU
  classical
  haveI := E.w.toExt.isDense
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hOneLeZ (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.depth6 := hE.1
  have hProfileOfSize : ∀ {p : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m p qq → ShiftChainCondition E.w E.sc E.depth6 E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  set tByPoint : SampleDomain → ν → ResidueVector E.w.D (E.P ^ e) := fun ω z => T z ω with hTLeT
  have hXVTNondeg : Uniform2 (pair2 X (pair2 V tByPoint)) := hU
  have hXSumTNondeg : Uniform2 (pair2 X (pair2 (E.addLiftedResidues V X) tByPoint)) := Locality.nondegenerate_comp_equiv hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hXNondeg : Uniform2 X := Locality.nondegenerate_fst_of_pair hXVTNondeg
  have hPairNondeg8 : Uniform2 (pair2 V tByPoint) := Locality.nondegenerate_snd_of_pair hXVTNondeg
  have hVNondeg : Uniform2 V := Locality.nondegenerate_fst_of_pair hPairNondeg8
  have hSndNondeg : Uniform2 tByPoint := Locality.nondegenerate_snd_of_pair hPairNondeg8
  have hTi : ∀ z, Uniform2 (T z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := T)).1 hSndNondeg).1 z
  have hExtendedPairNondeg : Uniform2 (pair2 (E.addLiftedResidues V X) tByPoint) := Locality.nondegenerate_snd_of_pair hXSumTNondeg
  have hSumNondeg : Uniform2 (E.addLiftedResidues V X) := Locality.nondegenerate_fst_of_pair hExtendedPairNondeg
  have hXVNondeg : Uniform2 (pair2 X V) :=
    Locality.nondegenerate_fst_of_pair (E := pair2 X V) (E' := tByPoint) (Locality.nondegenerate_comp_equiv hU (Equiv.prodAssoc _ _ _).symm)
  have hVXNondeg : Uniform2 (pair2 V X) := Locality.nondegenerate_comp_equiv hXVNondeg (Equiv.prodComm _ _)
  have hGatherXFixed : ∀ {p : GaloisWeightFamily L}, E.SizeParams m p (E.P ^ e * E.Υ ^ 2) → AuxiliaryTheory.PrimeCoordinates.Invariant2 X (E.ℛ.evalOrZero p _ X) :=
    fun hf => E.ℛ.fix X (hProfileOfSize hf) hf.2.2.2.2 hXNondeg
  have hGatherVFixed : ∀ {p : GaloisWeightFamily L}, E.SizeParams m p (E.P ^ e * E.Υ ^ 4) → AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 V tByPoint) (E.ℛ.evalOrZero p _ V) :=
    fun hf => (E.ℛ.fix V (hProfileOfSize hf) hf.2.2.2.2 hVNondeg).mono (fun o o' h => congrArg Prod.fst h)
  have hGatherVInFixedPolar : ∀ {p : GaloisWeightFamily L}, E.SizeParams m p (E.P ^ e * E.Υ ^ 4) → InFixedPolar (E.ℛ.evalOrZero p _ V) :=
    fun hf => E.ℛ.outputNode V (hProfileOfSize hf) hf.2.2.2.2 hVNondeg
  have hProfileEstimate : ∀ {p : GaloisWeightFamily L}, E.SizeParams m p (E.P ^ e * E.Υ ^ 4) →
      AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 (E.addLiftedResidues V X) tByPoint) (E.ℛ.evalOrZero p _ (E.addLiftedResidues V X)) :=
    fun hf => (E.ℛ.fix (E.addLiftedResidues V X) (hProfileOfSize hf) hf.2.2.2.2 hSumNondeg).mono (fun o o' h => congrArg Prod.fst h)
  have hGatherSumInFixedPolar : ∀ {p : GaloisWeightFamily L}, E.SizeParams m p (E.P ^ e * E.Υ ^ 4) → InFixedPolar (E.ℛ.evalOrZero p _ (E.addLiftedResidues V X)) :=
    fun hf => E.ℛ.outputNode (E.addLiftedResidues V X) (hProfileOfSize hf) hf.2.2.2.2 hSumNondeg
  have hFamilySizeImp2 : ∀ {c : ν → GaloisWeightFamily L}, (∀ z, E.SizeParams m (c z) (E.P ^ e)) →
      AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 V tByPoint) (E.combinedOutput c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (hProfileOfSize (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have hFamilySizeImp : ∀ {c : ν → GaloisWeightFamily L}, (∀ z, E.SizeParams m (c z) (E.P ^ e)) →
      AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 (E.addLiftedResidues V X) tByPoint) (E.combinedOutput c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (hProfileOfSize (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have hTInFixedPolar : ∀ {c : ν → GaloisWeightFamily L}, (∀ z, E.SizeParams m (c z) (E.P ^ e)) → InFixedPolar (E.combinedOutput c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun z _ =>
      E.ℛ.outputNode (T z) (hProfileOfSize (hc z)) (hc z).2.2.2.2 (hTi z)
  have hXPartition : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W X) := ZeroEstimates.Field.Quantitative2.partition_element_output hXNondeg.1
  obtain ⟨u', hu', ho', hGradingAux2, hUpperTails2⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hXVTNondeg (1 : ℝ≥0)
  obtain ⟨u'', hu'', hBoxBound, hGradingAux, hUpperTails⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hXSumTNondeg (1 : ℝ≥0)
  simp only [one_smul] at ho' hGradingAux2 hUpperTails2 hBoxBound hGradingAux hUpperTails
  have hSOneUpperTail := hUpperTails _ (hGatherSumInFixedPolar hs₁) (hProfileEstimate hs₁)
  have hSZeroGradingBound := hGradingAux _ (hGatherXFixed hs₀)
  have hBUpperTail := hUpperTails _ (hTInFixedPolar hb) (hFamilySizeImp hb)
  have hSOneFixedCancellation := hUpperTails2 _ (hGatherVInFixedPolar hs₁) (hGatherVFixed hs₁)
  have hSZeroUpperTailCancellation := hGradingAux2 _ (hGatherXFixed hs₀)
  have hProfileCompat := hUpperTails2 _ (hTInFixedPolar hb) (hFamilySizeImp2 hb)
  have hACombinedCancellation := ho'.compatible_box (ho'.compatible_box (hGradingAux2 _ (hGatherXFixed ha₁)) (hUpperTails2 _ (hGatherVInFixedPolar ha₀) (hGatherVFixed ha₀))) (hUpperTails2 _ (hTInFixedPolar ha) (hFamilySizeImp2 ha))
  have hCombinedBoxBound := hBoxBound.compatible_box (hBoxBound.compatible_box hSOneUpperTail hSZeroGradingBound) hBUpperTail
  have hBoxCompat2 := ho'.compatible_box (ho'.compatible_box hSOneFixedCancellation hSZeroUpperTailCancellation) hProfileCompat
  have hScaledUpsilonCubeLeFourth : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have hUpsilonPos : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hUpsilonPos (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X hVXNondeg hScaledUpsilonCubeLeFourth).1
  have hAddFailureBound : prob (fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues V X) o ≠ 1 * E.w.galoisIntegerLift 1 V o + lift2 (E.w.galoisConjugateBasis 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues V X) o ≠ 1 * E.w.galoisIntegerLift 1 V o + lift2 (E.w.galoisConjugateBasis 1) (X o)) =
        fun o => E.w.galoisIntegerLift 1 (E.addLiftedResidues V X) o ≠ E.w.galoisIntegerLift 1 V o + E.w.galoisIntegerLift 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.tauPos.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [AuxiliaryTheory.PrimeCoordinates.Uniform2.H hXNondeg, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have hOneLeT : 1 ≤ E.sc.T := le_trans hOneLeZ hZT
    nlinarith
  have hSOneEstimate := ZetaTheory.RealizationSystem.dist_shift_box_add_partition_le E.ℛ (by omega) (hProfileOfSize hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 hVXNondeg hSumNondeg hH 1
    (Or.inl rfl) (fun x => lift2 (E.w.galoisConjugateBasis 1) x) hAddFailureBound
  have e₁ : (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T) ⊞₂ partitionValue E.w.W X =
      E.combinedOutput b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.evalOrZero s₀ _ X ⊞₂ (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ partitionValue E.w.W X)) := by
    rw [box_comm (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ E.ℛ.evalOrZero s₀ _ X), hBoxBound.box_add_assoc hBUpperTail (hBoxBound.compatible_box hSOneUpperTail hSZeroGradingBound),
      box_comm (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X)), hBoxBound.box_add_assoc hSZeroGradingBound hSOneUpperTail]
  have e₂ : (E.ℛ.evalOrZero s₁ _ V ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T) ⊞₂ partitionValue E.w.W X =
      E.combinedOutput b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.evalOrZero s₀ _ X ⊞₂ (E.ℛ.evalOrZero s₁ _ V ⊞₂ partitionValue E.w.W X)) := by
    rw [box_comm (E.ℛ.evalOrZero s₁ _ V ⊞₂ E.ℛ.evalOrZero s₀ _ X), ho'.box_add_assoc hProfileCompat (ho'.compatible_box hSOneFixedCancellation hSZeroUpperTailCancellation),
      box_comm (E.ℛ.evalOrZero s₁ _ V), ho'.box_add_assoc hSZeroUpperTailCancellation hSOneFixedCancellation]
  have hd : dist ((E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T) ⊞₂ partitionValue E.w.W X)
      ((E.ℛ.evalOrZero s₁ _ V ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T) ⊞₂ partitionValue E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := dist_box_eq_of_compatible (E.combinedOutput b (fun _ => E.P ^ e) T) (E.ℛ.evalOrZero s₀ _ X ⊞₂ (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ partitionValue E.w.W X))
      (E.combinedOutput b (fun _ => E.P ^ e) T) (E.ℛ.evalOrZero s₀ _ X ⊞₂ (E.ℛ.evalOrZero s₁ _ V ⊞₂ partitionValue E.w.W X))
    have h2 := dist_box_eq_of_compatible (E.ℛ.evalOrZero s₀ _ X) (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues V X) ⊞₂ partitionValue E.w.W X) (E.ℛ.evalOrZero s₀ _ X)
      (E.ℛ.evalOrZero s₁ _ V ⊞₂ partitionValue E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have hHeightTransfer := ZetaTheory.ImportedHeightTransferSite.gram_reduce_le_add_norm_mul_dist E.S hXPartition hu' hu'' ho' hBoxBound hACombinedCancellation hBoxCompat2 hCombinedBoxBound hd
  have hr1 : ∀ {p : GaloisWeightFamily L} {qq : ℕ} [NeZero qq] (Y : SampleDomain → ResidueVector E.w.D qq), E.SizeParams m p qq → Uniform2 Y →
      norm2 (E.ℛ.evalOrZero p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) hZPos.le two_ne_zero).1 h
  have hNormLeZPow : norm2 (E.combinedOutput a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have hZLeZPowSucc : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ hOneLeZ (by omega)
  have hnα : norm2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ V ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ V) (E.combinedOutput a (fun _ => E.P ^ e) T)
    have h2 := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le (E.ℛ.evalOrZero a₁ _ X) (E.ℛ.evalOrZero a₀ _ V)
    have h3 := hr1 X ha₁ hXNondeg
    have h4 := hr1 V ha₀ hVNondeg
    linarith
  have he := ModulusAssembly.err_mul_T_sq_le_inv_Z_pow E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (by positivity)
  have hm : norm2 (E.ℛ.evalOrZero a₁ _ X ⊞₂ E.ℛ.evalOrZero a₀ _ V ⊞₂ E.combinedOutput a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos hZPos k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZPos.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ hZPos.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.hundred_le]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [hHeightTransfer, hm.trans hfin]

end ZetaTheory.ZeroDensityData2.ThreeTermModulusSwap

end
