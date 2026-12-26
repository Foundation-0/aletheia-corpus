/- Reading edition
Compares the pairing of a subtracted assembled sum with the pairing of a sum built from
the matrix lift construction, up to an inverse power of the scale.
-/

module
public import P.Zeta.L.LayeredModuliAndLifts
public import P.Zeta.M.MatrixLiftReductionAndNondegeneracy
public import P.Zeta.U.UnimodularLiftCongruence
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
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
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Moduli

set_option maxHeartbeats 800000 in
theorem gram_le_gram_lift_add_err : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → GaloisWeightFamily L) (s : GaloisWeightFamily L) (G : Matrix ι ι ℤ)
      (copyCount3 multiplicity2 : ι → ℕ) [∀ i, NeZero (copyCount3 i)] [∀ i, NeZero (multiplicity2 i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (multiplicity2 i)) (H : ι → SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.SizeParams m (a i) (copyCount3 i)) → (∀ i, E.SizeParams m s (multiplicity2 i)) → (∀ i, E.SizeParams m (c i) E.top) →
      (∀ i, E.P ^ r ∣ copyCount3 i) → (∀ i, E.P ^ r ∣ multiplicity2 i) → (∀ i, multiplicity2 i * E.Υ ≤ copyCount3 i) → (∀ i, copyCount3 i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      pairing2 (E.S.reduce2 (E.combinedOutput a copyCount3 (fun i => subCastVal (X i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D))
               (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (shiftByMatrix E G (hGApprox E G r D H) (fun i => subCastVal (X i) (D i))))) ≤
        pairing2 (E.S.reduce2 (E.combinedOutput a copyCount3 (fun i => subCastVal (X i) (D i)) ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D)) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (hGApprox E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := UnimodularLift.lift_combination_and_card_bound (L := L) κ
  obtain ⟨c₂, hN⟩ := ZetaTheory.ZeroDensityData2.norm_sum_gather_le (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G copyCount3 multiplicity2 _ _ X D H hι hr hHeightNonpos hDetAux ha hs hc hRestriction hPD hDX hTop hU
  classical
  haveI := E.w.toExt.isDense
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hOneLeZ (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.depth6 := hE.1
  have hrLeCeilZFifth : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans hZCubeLeFifth).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, SampleDomain → ResidueVector E.w.D (copyCount3 i) := fun i => subCastVal (X i) (D i) with hX'
  set D'' : ι → SampleDomain → ResidueVector E.w.D E.top := hGApprox E G r D H with hSpecAux
  set W : ι → SampleDomain → ResidueVector E.w.D E.top := shiftByMatrix E G D'' X' with hW
  set xJoint : SampleDomain → ∀ i, ResidueVector E.w.D (copyCount3 i) := fun ω i => X' i ω
  set dJoint : SampleDomain → ∀ i, ResidueVector E.w.D (multiplicity2 i) := fun ω i => D i ω
  set hFamily : SampleDomain → ι → ResidueVector E.w.D (E.complementModulus r) := fun ω i => H i ω
  set wFamily : SampleDomain → ι → ResidueVector E.w.D E.top := fun ω i => W i ω
  set liftedDFamily : SampleDomain → ι → ResidueVector E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, hMAux⟩ := matrix_lift_nondegeneracy_properties E G r X D H hrLeCeilZFifth hPD hDetAux hU
  obtain ⟨hVc, hiv, hVAux⟩ :=
    hV E (hE.mono (by omega)) r G copyCount3 multiplicity2 X D H hι hr hHeightNonpos hDetAux hRestriction hPD hDX hTop hU
  have hTripleNondeg : Uniform2 (pair2 xJoint (pair2 dJoint hFamily)) := hM3
  have hZPairNondeg : Uniform2 (pair2 xJoint wFamily) := hMAux
  have hUc : Uniform2 (pair2 liftedDFamily xJoint) := hVc
  have hWProp : E.jointlyNondegenerate W := hM2
  have hZNondeg : Uniform2 xJoint := Locality.nondegenerate_fst_of_pair hTripleNondeg
  have hDHNondeg : Uniform2 (pair2 dJoint hFamily) := Locality.nondegenerate_snd_of_pair hTripleNondeg
  have hDNondeg : Uniform2 dJoint := Locality.nondegenerate_fst_of_pair hDHNondeg
  have hDNondeg2 : Uniform2 liftedDFamily := Locality.nondegenerate_fst_of_pair hUc
  have hXNondeg : ∀ i, Uniform2 (X' i) := hM1
  have hWCoordNondeg : ∀ i, Uniform2 (W i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := W)).1 hWProp).1 i
  have hDiNondeg : ∀ i, Uniform2 (D i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := D)).1 hDNondeg).1 i
  have hLiftedDCoordNondeg : ∀ i, Uniform2 (D'' i) := fun i => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := D'')).1 hDNondeg2).1 i
  have hSizeImplies : ∀ {b : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m b qq → ShiftChainCondition E.w E.sc E.depth6 E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  have hZFixed : AuxiliaryTheory.PrimeCoordinates.Invariant2 xJoint (E.combinedOutput a copyCount3 X') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (hSizeImplies (ha i)) (ha i).2.2.2.2 (hXNondeg i)).mono (fun o o' h => congrFun h i)
  have hPairFixed : AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 dJoint hFamily) (E.combinedOutput (fun _ => s) multiplicity2 D) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (hSizeImplies (hs i)) (hs i).2.2.2.2 (hDiNondeg i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have hPolar : InFixedPolar (E.combinedOutput (fun _ => s) multiplicity2 D) := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (D i) (hSizeImplies (hs i)) (hs i).2.2.2.2 (hDiNondeg i)
  have hWFixesCW : AuxiliaryTheory.PrimeCoordinates.Invariant2 wFamily (E.combinedOutput c (fun _ => E.top) W) :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (hSizeImplies (hc i)) (hc i).2.2.2.2 (hWCoordNondeg i)).mono (fun o o' h => congrFun h i)
  have hNB : InFixedPolar (E.combinedOutput c (fun _ => E.top) W) := ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
    E.ℛ.outputNode (W i) (hSizeImplies (hc i)) (hc i).2.2.2.2 (hWCoordNondeg i)
  have hDDetermined : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.upper_companion r (D l) o = E.upper_companion r (D l) o' := fun l => by
      funext j
      rw [ModulusAssembly.upper_companion_eq, ModulusAssembly.upper_companion_eq, h1 l]
    show hGApprox E G r D H i o = hGApprox E G r D H i o'
    funext j
    simp only [hGApprox, ZeroDensityData2.matrixCombine, hres, h2 i]
  have hDHFixesLiftedDTerm : AuxiliaryTheory.PrimeCoordinates.Invariant2 (pair2 dJoint hFamily) (E.combinedOutput c (fun _ => E.top) D'') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.fixedByStabilizer_finsetBoxSum2 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (hSizeImplies (hc i)) (hc i).2.2.2.2 (hLiftedDCoordNondeg i)).mono (fun o o' h =>
        hDDetermined i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have hLiftedDTermInFixedPolar : InFixedPolar (E.combinedOutput c (fun _ => E.top) D'') :=
    ZeroEstimates.Field.Quantitative2.LowerBound.PolarMembership.inFixedPolar_finsetBoxSum E.w _ fun i _ =>
      E.ℛ.outputNode (D'' i) (hSizeImplies (hc i)) (hc i).2.2.2.2 (hLiftedDCoordNondeg i)
  have hZLoc : AuxiliaryTheory.PrimeCoordinates.Loc xJoint := hZNondeg.1
  have hPartitionZSpec : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W xJoint) := ZeroEstimates.Field.Quantitative2.partition_element_output hZLoc
  obtain ⟨u', hu', ho', hGradingAux, hUpperTails2⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hTripleNondeg (1 : ℝ≥0)
  obtain ⟨u'', hu'', hOBound, hGradingAux2, hUpperTails⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hZPairNondeg (1 : ℝ≥0)
  simp only [one_smul] at ho' hGradingAux hUpperTails2 hOBound hUpperTails
  have hKA : Filtration2.CancelsOnSteps (partitionValue E.w.W xJoint) u' (E.combinedOutput a copyCount3 X' ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D) :=
    ho'.compatible_box (hGradingAux _ hZFixed) (hUpperTails2 _ hPolar hPairFixed)
  have hLiftedDCancelsOnSteps : Filtration2.CancelsOnSteps (partitionValue E.w.W xJoint) u' (E.combinedOutput c (fun _ => E.top) D'') := hUpperTails2 _ hLiftedDTermInFixedPolar hDHFixesLiftedDTerm
  have hWCancelsOnSteps : Filtration2.CancelsOnSteps (partitionValue E.w.W xJoint) u'' (E.combinedOutput c (fun _ => E.top) W) := hUpperTails _ hNB hWFixesCW
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have hLiftedDWComparison := ZetaTheory.RealizationSystem.dist_gather_box_sum_affine_le E.ℛ (a := c) (X := D'') (X' := W) (Z := xJoint) hν (by omega)
    (fun i => hSizeImplies (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc hWCoordNondeg
    (by rw [AuxiliaryTheory.PrimeCoordinates.Uniform2.H hZNondeg]; exact hVAux) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * lift2 (E.w.galoisConjugateBasis 1) (z l)) hiv
  have hHeightTransfer := ZetaTheory.ImportedHeightTransferSite.gram_reduce_le_add_norm_mul_dist E.S hPartitionZSpec hu' hu'' ho' hOBound hKA hLiftedDCancelsOnSteps hWCancelsOnSteps hLiftedDWComparison
  have hnA : norm2 (E.combinedOutput a copyCount3 X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a copyCount3 X' hι ha hXNondeg
  have hnS : norm2 (E.combinedOutput (fun _ => s) multiplicity2 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) multiplicity2 D hι hs hDiNondeg
  have hnα : norm2 (E.combinedOutput a copyCount3 X' ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.normFromZero_boxAdd_le _ _).trans (by linarith)
  have he := ModulusAssembly.err_mul_T_sq_le_inv_Z_pow E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (by positivity)
  have hm : norm2 (E.combinedOutput a copyCount3 X' ⊞₂ E.combinedOutput (fun _ => s) multiplicity2 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos hZPos k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZPos.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ hZPos.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.hundred_le]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [hHeightTransfer, hm.trans hfin]

end Moduli

end ZetaTheory.ZeroDensityData2

end
