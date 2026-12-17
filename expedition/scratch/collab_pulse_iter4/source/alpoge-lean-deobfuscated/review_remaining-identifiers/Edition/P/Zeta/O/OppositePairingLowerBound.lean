/- Reading edition
Proves stabilizer invariance and polar membership for finite box sums and weighted
reduction sums, then derives exact and quantitative lower bounds for the pairing of
opposite elements at a descent step.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.C.CenteredAdjustedHeightAndGridSums
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2.OppositeUpperBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CancelChain

theorem finset_box_sum_fixed_and_in_fixed_polar (E : ZeroDensityData2 L) {Γ σ : Type} (Z : SampleDomain → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, AuxiliaryTheory.PrimeCoordinates.Invariant2 Z (u i) ∧ InFixedPolar (u i)) :
    AuxiliaryTheory.PrimeCoordinates.Invariant2 Z (coneSum s u) ∧ InFixedPolar (coneSum s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
    exact congrArg (coneSum s) (funext fun i => (hu i).1 g hg)
  · unfold coneSum
    generalize s.toList = l
    induction l with
    | nil => exact (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (ZeroEstimates.Field.Ext.polar_weighted_box E.w.toLocalExpansionData.toExt).2.1 _ _ (hu i).2 ih

theorem zero_moment_fixed_and_in_fixed_polar (E : ZeroDensityData2 L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q)
    (hres : ∀ j, Loc (E.upper_companion (j + 1) X) ∧ determinedBy (E.upper_companion (j + 1) X) X) :
    (E.piSuffixProd σ r X).mean2 = 0 ∧ AuxiliaryTheory.PrimeCoordinates.Invariant2 X (E.piSuffixProd σ r X) ∧ InFixedPolar (E.piSuffixProd σ r X) := by
  have hpp : ∀ j, ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData ((σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (E.upper_companion (j + 1) X)) :=
    fun j => (ZeroEstimates.Field.Quantitative2.partition_element_output (hres j).1).smul _
  refine ⟨?_, finset_box_sum_fixed_and_in_fixed_polar E X _ _ fun j => ⟨?_, (hpp j).outputNode⟩⟩
  · unfold ZeroDensityData2.piSuffixProd
    rw [ZeroEstimates.Field.Quantitative2.firstMoment_finsetBoxSum]
    exact Finset.sum_eq_zero fun j _ => (hpp j).first_moment_eq_zero2
  · intro g hg
    rw [smul_comm g, ((AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer (hres j).1).mono (hres j).2) g hg]

theorem reduction_loc_and_determined_by (E : ZeroDensityData2 L) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.upper_companion k X) ∧ determinedBy (E.upper_companion k X) X := by
  refine ⟨hX.comp fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ k) (lift2 (E.w.galoisConjugateBasis 1) x), fun ω ω' h => ?_⟩
  show coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ k) (lift2 (E.w.galoisConjugateBasis 1) (X ω)) = coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ k) (lift2 (E.w.galoisConjugateBasis 1) (X ω'))
  rw [h]

theorem opposite_pairing_lower_bound (E : ZeroDensityData2 L) (F : E.DescentStepData)
    (hres : ∀ j, Loc (E.upper_companion (j + 1) F.X.baseCoord7) ∧ determinedBy (E.upper_companion (j + 1) F.X.baseCoord7) F.X.baseCoord7)
    (u' : E.w.W.M.F) (hu' : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u') (hTopNegCompatible : Filtration2.IsOpposite (partitionValue E.w.W F.X.V) u')
    (hCancels10 : ∀ y : E.w.W.M.F, InFixedPolar y → Invariant2 F.X.baseCoord7 y → Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' y) :
    -(F.σ 0 * H F.X.V) ≤ E.S.b u' (E.S.nu2 F.digitPartitionSum) := by
  have hU := F.X.exists_uniform_multiplier_of_lifts
  have hNondegX : Uniform2 F.X.baseCoord7 := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair hU
  have hV : Uniform2 F.X.V := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hU)
  have hIndepXV : AuxiliaryTheory.PrimeCoordinates.Indep F.X.baseCoord7 F.X.V :=
    (AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hLocV : Loc F.X.V := hV.1
  have hSigmaZeroNonneg : 0 ≤ F.σ 0 := by
    have := F.hAnti2 (Nat.zero_le F.r)
    rw [F.shift_zero6 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := partitionValue E.w.W F.X.V with hy
  set x := E.piSuffixProd F.σ F.r F.X.baseCoord7 with hx
  obtain ⟨hxm, hxAux, hxFamily⟩ := zero_moment_fixed_and_in_fixed_polar E F.σ F.r F.X.baseCoord7 hres
  have hyField : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData y := ZeroEstimates.Field.Quantitative2.partition_element_output hLocV
  have hyFixedByStabilizer : AuxiliaryTheory.PrimeCoordinates.Invariant2 F.X.V y := AuxiliaryTheory.PrimeCoordinates.partitionElement_fixedByStabilizer hLocV
  have hCancelsX : Filtration2.CancelsOnSteps y u' x := hCancels10 x hxFamily hxAux
  have hCancelsOnY : Filtration2.CancelsOnSteps y u' y := Filtration2.IsOpposite.compatible_left hTopNegCompatible
  have hCancelsSelf : Filtration2.CancelsOnSteps y u' u' := Filtration2.IsOpposite.compatible_right hTopNegCompatible
  have hSmulOpposite : Filtration2.IsOpposite (t • y) (t • u') := hTopNegCompatible.smul t
  have hkx : Filtration2.CancelsOnSteps (t • y) (t • u') x := Filtration2.IsOpposite.compatible_smul_pair hTopNegCompatible hCancelsX t
  have hku : Filtration2.CancelsOnSteps (t • y) (t • u') u' := Filtration2.IsOpposite.compatible_smul_pair hTopNegCompatible hCancelsSelf t
  have hSmulAux := ZetaTheory.ImportedHeightTransferSite.b_box_add_gram_of_opposite E.S (hyField.smul t) (hu'.smul t) hSmulOpposite hkx hku hxm hu'.first_moment_eq_zero2
  have hFEqAddSmul : F.digitPartitionSum = x ⊞₂ t • y := rfl
  rw [hFEqAddSmul, hSmulAux]
  have hbase : pairing2 u' x ≤ E.S.b u' (E.S.nu2 x) := by
    have := (E.S.stageFactor.inner_le_busemann u' x).1
    rwa [ZeroEstimates.centered_of_first_moment_zero hu'.first_moment_eq_zero2, ZeroEstimates.centered_of_first_moment_zero hxm] at this
  have hyx : pairing2 y x = 0 := by
    have h2 := ZeroEstimates.Field.Quantitative2.LocalEstimates9.gram_box_of_indep2 E.w.toLocalExpansionData hIndepXV (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨hxAux, hxFamily⟩ (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData F.X.baseCoord7)
      (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData F.X.V) ⟨hyFixedByStabilizer, hyField.outputNode⟩
    rw [MetricCone.inner_comm]
    simpa using h2
  have hGramUPrimeXZero : pairing2 u' x = 0 := by
    have h1 := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hTopNegCompatible x).1 hCancelsX
    rw [MetricCone.inner_comm x y, hyx] at h1
    rw [MetricCone.inner_comm]
    linarith
  have hGramYYEqEntropy : pairing2 y y = H F.X.V := by
    rw [MetricCone.inner_self, hy, AuxiliaryTheory.PrimeCoordinates.normFromZero_partitionElement_sq hLocV]
  have huy : pairing2 u' (t • y) = -(F.σ 0 * H F.X.V) := by
    have h1 := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hTopNegCompatible y).1 hCancelsOnY
    rw [MetricCone.inner_smul_right2, MetricCone.inner_comm u' y, ht, Real.coe_toNNReal _ hSigmaZeroNonneg]
    rw [hGramYYEqEntropy] at h1
    have : pairing2 y u' = -H F.X.V := by linarith
    rw [this]
    ring
  linarith

end CancelChain

theorem pairing_lower_bound_of_band_approximant (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
    ∀ u' : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData u' → Filtration2.IsOpposite (partitionValue E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, Invariant2 F.X.V y → Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, InFixedPolar y → Invariant2 F.X.baseCoord7 y → Filtration2.CancelsOnSteps (partitionValue E.w.W F.X.V) u' y) →
      -(F.σ 0 * H F.X.V) - E.g.β * (E.Z ^ k)⁻¹ / 2 ≤ E.S.b u' (E.S.nu2 F.digitPartitionSum) := by
  intro k
  refine ⟨0, 0, fun E _ F _ u' hu' hTopNegCompatible _ hCancels10 => ?_⟩
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.betaPos.le (inv_nonneg.2 (pow_pos hZPos k).le)
  have := CancelChain.opposite_pairing_lower_bound E F (fun j =>
    CancelChain.reduction_loc_and_determined_by E F.X.baseCoord7 (AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair F.X.exists_uniform_multiplier_of_lifts).1 (j + 1)) u' hu' hTopNegCompatible hCancels10
  linarith

end ZetaTheory.ZeroDensityData2.DescentStep2.OppositeUpperBound

end
