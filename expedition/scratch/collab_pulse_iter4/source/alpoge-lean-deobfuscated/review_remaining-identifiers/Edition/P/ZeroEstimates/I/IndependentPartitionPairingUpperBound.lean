/- Reading edition
Bounds the increase in the local pairing with a weighted mixed-pair filtration when adding
the partition element of a finite-valued observable independent of a stabilizer-fixing
base observable.
-/

module
public import P.ZeroEstimates.S.SignedDigitStepCancellation
public import P.ZeroEstimates.P.PathApproximationBoundsAndReduction
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights
import P.ZeroEstimates.I.IsometricFiltrationRaysAndSuperadditivity
import P.ZeroEstimates.L.LocalExpansionHeightDefinitions
import P.ZeroEstimates.S.StageEquivarianceAndCenteredPairings
import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
import P.ZeroEstimates.A.AdaptedPathOutputGeometry
import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
import P.ZeroEstimates.C.CenteredAdjustedHeightAndGridSums
import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.EntropyBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem stageFactor_pairing_add_partition_le (p : Place2 L) {Γ₁ : Type} {W₁ : SampleDomain → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : InFixedPolar Λ) (hFixed44 : PrimeCoordinates.Invariant2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, SampleDomain → Γ α} (hE : ∀ α, determinedBy (E α) W₁) (hIndep46 : mutuallyIndep E) (s : κ → ℝ≥0) :
    (w.stageFactor p).b (Λ ⊞₂ partitionValue w.W fun o α => V α o)
        ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s)) ≤
      (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.isDense w.toLocalExpansionData.toExt
  set z := ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s with hz
  obtain ⟨B, hBExpansion, hBRep⟩ := Uniform2.exists_representative_of_blocks hV hVW
  have htop : B.top w.W = partitionValue w.W (fun o α => V α o) := SignedDigitExpansion.Is.top (W := w.W) hBExpansion
  have hTopNegRelation : Filtration2.IsOpposite (B.top w.W) (B.neg2 w.W) := LowerBound.top_neg_isOpposite w.toLocalExpansionData B
  have hsum' : B.neg2 w.W ⊞₂ B.top w.W = 0 := by rw [box_comm]; exact hTopNegRelation
  have hTopProperty : InAdaptedPathRange w.toLocalExpansionData (B.top w.W) := htop ▸ partition_element_output hBExpansion.compare_of_coordinate_dependence
  have hNegProperty : InAdaptedPathRange w.toLocalExpansionData (B.neg2 w.W) := block_neg_output B
  have hTopFirstMomentZero : (B.top w.W).mean2 = 0 := hTopProperty.first_moment_eq_zero2
  have hNegFirstMomentZero : (B.neg2 w.W).mean2 = 0 := hNegProperty.first_moment_eq_zero2
  have hGraphOrthogonal := LowerBound.orthogonality_of_coordinate_separation w.toLocalExpansionData B hΛ (Invariant2.agreeOff (W := w.W) hFixed44 hBRep)
  have hx0 : (Λ ⊞₂ B.top w.W).mean2 = 0 := by rw [Filtration2.degree_box, hΛ.mean2, hTopFirstMomentZero, add_zero]
  have hxk : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ ⊞₂ B.top w.W) :=
    LowerBound.cancelsOnSteps_add w.toLocalExpansionData B hGraphOrthogonal.1 (Filtration2.IsOpposite.compatible_left hTopNegRelation)
  have hip : pairing2 (Λ ⊞₂ B.top w.W) (B.neg2 w.W) + pairing2 (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hTopNegRelation _).1 hxk; linarith
  have hSumAux := busemann_add_le_of_split (w.stageFactor p) (x := Λ ⊞₂ B.top w.W) hx0 hNegFirstMomentZero hTopFirstMomentZero hsum'
    (hNegProperty.dist_nu_smul (adapted_path_distance_identity _) p hTopProperty) hip (GaussianTruncationApproximation.volume_stageMap_zero (w.stageFactor p) z)
  rw [Filtration2.IsOpposite.box_opposite_cancel hTopNegRelation hGraphOrthogonal.1] at hSumAux
  have hELoc : ∀ α, Loc (E α) := fun α => hW₁.of_determined (hE α)
  have hVDependsOnFamily : ∀ α, determinedBy (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have hVLoc : ∀ α, Loc (V α) := fun α => hV.1.of_determined (hVDependsOnFamily α)
  have hZFirstMomentZero : z.mean2 = 0 := by
    rw [hz, ZeroEstimates.mixRows, firstMoment_finsetBoxSum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Filtration2.degree_smul, (partition_element_output (h := w.toLocalExpansionData) ((hELoc α).pair2 (hVLoc α))).first_moment_eq_zero2, mul_zero]
  have hb := Pairing4.gram_centered_le_pairing w.toLocalExpansionData p (B.neg2 w.W) z
  rw [centered_of_first_moment_zero hNegFirstMomentZero, centered_of_first_moment_zero hZFirstMomentZero] at hb
  have hNegLogCardLeGram : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ pairing2 (B.neg2 w.W) (partitionValue w.W (pair2 (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (hVDependsOnFamily α)
    rw [(partitionElement_pair_of_indep (W := w.W) hind).1]
    have h1 := inner_box_left_of_compatible (B.neg2 w.W) (partitionValue w.W (E α)) (partitionValue w.W (V α))
    have hNegGramEZero : pairing2 (B.neg2 w.W) (partitionValue w.W (E α)) = 0 :=
      (LowerBound.orthogonality_of_coordinate_separation w.toLocalExpansionData B (partition_element_output (hELoc α)).outputNode
        (Invariant2.agreeOff (W := w.W) ((partitionElement_fixedByStabilizer (W := w.W) (hELoc α)).mono (hE α)) hBRep)).2.2
    have hGramAux := LowerBound.cancelsOnSteps_of_on2 w.toLocalExpansionData B (DigitPartitions.on_of_fixed (W := w.W) hBExpansion ((partitionElement_fixedByStabilizer (W := w.W) (hVLoc α)).mono (hVDependsOnFamily α)))
    have hVs := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero hTopNegRelation _).1 hGramAux
    have hGramVTopEqEntropy : pairing2 (partitionValue w.W (V α)) (B.top w.W) = H (V α) := by
      rw [inner_comm, htop]; exact gram_partitionElement_of_coarser hV.1 (hVDependsOnFamily α)
    have hH := ZeroEstimates.entropy_le_log_card (hVLoc α)
    rw [inner_comm (B.neg2 w.W) (partitionValue w.W (V α))] at h1
    linarith
  have hNegWeightedLogSumLeGram : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ pairing2 (B.neg2 w.W) z := by
    refine le_trans ?_ (PrimeCoordinates.sum_inner_le_inner_finset_box_sum (B.neg2 w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [inner_smul_right2]
    have := mul_le_mul_of_nonneg_left (hNegLogCardLeGram α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end ZeroEstimates.Field.Quantitative2.EntropyBounds2
