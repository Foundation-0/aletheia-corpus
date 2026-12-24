/- Reading edition
Upper-bounds the descent-step pairing by replacing the combined evaluation point with the
weighted low-digit partition sum alone, up to an inverse-power error under stability and
band-approximant hypotheses.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.ZeroEstimates.P.PolarAndStabilizerCoverEstimates
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_le_pairing_low_digits_sum (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.gatheredWeight (E.S.nu2 F.digitPartitionSum) ≤ E.S.b F.gatheredWeight (E.S.nu2 (E.piSuffixProd F.σ F.r F.X.baseCoord7)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.isDense
  have hU := F.X.exists_uniform_multiplier_of_lifts
  have hXNondeg : Uniform2 F.X.baseCoord7 :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := F.X.baseCoord7) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : Uniform2 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair (E := F.X.baseCoord7) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : Uniform2 F.X.V :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : AuxiliaryTheory.PrimeCoordinates.Indep F.X.baseCoord7 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (nondegenerate_pair_iff.mp hU).2.2
  have hI : AuxiliaryTheory.PrimeCoordinates.Indep F.X.baseCoord7 F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hVPairNondeg : Uniform2 (pair2 F.X.V F.X.baseCoord7) :=
    nondegenerate_pair_iff.mpr ⟨hV, hXNondeg, hI.symm⟩
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.sizeParams.1, F.sizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.sizeParams.2.2.2.1⟩
  have hOutputPolar : InFixedPolar F.gatheredWeight := E.ℛ.outputNode F.X.baseCoord7 hParams F.sizeParams.2.2.2.2 hXNondeg
  have hFixed6 : Invariant2 F.X.baseCoord7 F.gatheredWeight := E.ℛ.fix F.X.baseCoord7 hParams F.sizeParams.2.2.2.2 hXNondeg
  have hres : ∀ j : ℕ, determinedBy (E.upper_companion (j + 1) F.X.baseCoord7) F.X.baseCoord7 := by
    intro j o o' h
    exact congrArg (fun x : ResidueVector E.w.D F.S.Ω =>
      coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (E.w.galoisIntegerLift 1 (fun _ => x) o)) h
  have hLocal : ∀ j : ℕ, Loc (E.upper_companion (j + 1) F.X.baseCoord7) := fun j => hXNondeg.1.of_determined (hres j)
  have hInPolar : InFixedPolar (E.piSuffixProd F.σ F.r F.X.baseCoord7) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun j _ =>
      ((ZeroEstimates.Field.Quantitative2.partition_element_output (h := E.w.toLocalExpansionData) (hLocal j)).smul _).outputNode
  have hFixed : Invariant2 F.X.baseCoord7 (E.piSuffixProd F.σ F.r F.X.baseCoord7) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun j _ =>
      AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_smul ((partitionElement_fixedByStabilizer (hLocal j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (t • partitionValue E.w.W F.X.V) :=
    (ZeroEstimates.Field.Quantitative2.partition_element_output (h := E.w.toLocalExpansionData) hV.1).smul t
  obtain ⟨u', hu', hUMain, -, hUTail⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hVPairNondeg t
  have key := E.S.b_box_add_gram_of_opposite hu hu' hUMain (hUTail _ hInPolar hFixed) (hUTail _ hOutputPolar hFixed6) hInPolar.mean2 hOutputPolar.mean2
  have hip : pairing2 F.gatheredWeight (t • partitionValue E.w.W F.X.V) = 0 := by
    rw [inner_smul_right2, (gram_pair_of_indep_fixed hI hFixed6).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
    exact mul_nonneg E.g.betaPos.le (inv_nonneg.mpr (pow_pos hZPos k).le)
  show E.S.b F.gatheredWeight (E.S.nu2 (E.piSuffixProd F.σ F.r F.X.baseCoord7 ⊞₂ t • partitionValue E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end ZetaTheory.ZeroDensityData2.DescentStep2

end
