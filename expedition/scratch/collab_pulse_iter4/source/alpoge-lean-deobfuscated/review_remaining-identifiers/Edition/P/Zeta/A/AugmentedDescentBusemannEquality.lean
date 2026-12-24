/- Reading edition
Proves zero scalar multiplication in a cone metric space, shows the initial factorization
coordinate is determined by the digits and auxiliary variable, and deduces exact Busemann
invariance under adding the auxiliary summand.
-/

module

public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.C.CascadeFrameNondegeneracy
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cone_zero_smul {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  MetricCone2.eq_of_norm_le_and_sq_le_gram (by rw [MetricCone.normOf_smul, MetricCone2.inner_zero_right2, MetricCone2.normOf_zero]; simp)

theorem base_determinedBy_digits_pair {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (X : Construction3 S D) :
    determinedBy (X.X 0) (pair2 X.baseCoord7 X.V) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  funext c
  simp [Construction3.X, Construction3.baseVal3, Construction3.T, h.1, h.2]

theorem pairing_nu_eq_pairing_nu_node_poly_except (E : ZeroDensityData2 L) (F : E.DescentStepData) :
    E.S.b F.B (E.S.nu2 (augmentedDescentSum F)) = E.S.b F.B (E.S.nu2 F.digitPartitionSum) := by
  have hU : Uniform2 (pair2 F.X.baseCoord7 (pair2 F.X.V (pair2 F.X.A F.X.U))) := F.X.exists_uniform_multiplier_of_lifts
  obtain ⟨hXAuxNondeg, hRestNondeg, hXIndepRest⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hV, hAU, hVIndepAU⟩ := nondegenerate_pair_iff.1 hRestNondeg
  obtain ⟨hA, -, -⟩ := nondegenerate_pair_iff.1 hAU
  have hXVIndepAU : AuxiliaryTheory.PrimeCoordinates.Indep (pair2 F.X.baseCoord7 F.X.V) (pair2 F.X.A F.X.U) := (Indep.box_assoc2 hXIndepRest hVIndepAU).1
  have hPairIndepA : AuxiliaryTheory.PrimeCoordinates.Indep (pair2 F.X.baseCoord7 F.X.V) F.X.A := hXVIndepAU.mono (factors_through_self _) (fst_factors_through_pair _ _)
  have hPairVNondeg : Uniform2 (pair2 F.X.baseCoord7 F.X.V) :=
    nondegenerate_pair_iff.2 ⟨hXAuxNondeg, hV, hXIndepRest.mono (factors_through_self _) (fst_factors_through_pair _ _)⟩
  have hAPairVNondeg : Uniform2 (pair2 F.X.A (pair2 F.X.baseCoord7 F.X.V)) := nondegenerate_pair_iff.2 ⟨hA, hPairVNondeg, hPairIndepA.symm⟩
  obtain ⟨u', hu', hUCompat, -, hKLe⟩ :=
    ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hAPairVNondeg (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • partitionValue E.w.W F.X.A = 0 := by rw [ht]; exact cone_zero_smul _
    rw [show augmentedDescentSum F = F.digitPartitionSum ⊞₂ (F.σ 0).toNNReal • partitionValue E.w.W F.X.A from rfl, h0, box_zero]
  have hu : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData ((F.σ 0).toNNReal • partitionValue E.w.W F.X.A) :=
    ⟨(PartitionPath.F (Setoid.ker F.X.A)).rescaleTime (F.σ 0).toNNReal,
      chainClosure_reachable.scale (partitionPath_isAdapted hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (partitionPath_isAdapted hA.1)⟩
  have hXZeroNondeg : Uniform2 (F.X.X 0) := by
    have h0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    have h1 := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 h0).2.1).1
    exact (nondegenerate_family_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hBN : InFixedPolar F.B := E.ℛ.outputNode (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg
  have hBFixed : Invariant2 (pair2 F.X.baseCoord7 F.X.V) F.B :=
    Invariant2.mono (E.ℛ.fix (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg) (base_determinedBy_digits_pair F.X)
  have hBaseLoc : Loc F.X.baseCoord7 := hXAuxNondeg.1
  have hres : ∀ j : ℕ, determinedBy (E.upper_companion (j + 1) F.X.baseCoord7) (pair2 F.X.baseCoord7 F.X.V) := by
    intro j ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    exact congrArg (fun x => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ (j + 1)) (E.w.galoisIntegerLift 1 (fun _ => x) ω)) h.1
  have hPairClosure := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) (pair2 F.X.baseCoord7 F.X.V)).1
  have hModelFixed : Invariant2 (pair2 F.X.baseCoord7 F.X.V) (E.piSuffixProd F.σ F.r F.X.baseCoord7) := by
    refine hPairClosure.coneSum fun j _ => hPairClosure.smul _ _ ?_
    exact Invariant2.mono (partitionElement_fixedByStabilizer (hPairVNondeg.1.of_determined (hres j))) (hres j)
  have hScaledPartitionFixed : Invariant2 (pair2 F.X.baseCoord7 F.X.V) ((F.σ 0).toNNReal • partitionValue E.w.W F.X.V) :=
    hPairClosure.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer hV.1) (snd_factors_through_pair _ _))
  have hBoxFixed2 : Invariant2 (pair2 F.X.baseCoord7 F.X.V) F.digitPartitionSum := hPairClosure.box _ hModelFixed _ hScaledPartitionFixed
  have hExtSpec := Ext.polar_weighted_box E.w.toExt
  have hFixedPolarClosed : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} := ⟨by
      have h0 := polar_partitionElement (W := E.w.W) (Loc.of_determined hA.1 (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
      rwa [partitionElement_const] at h0, fun c x hx => hExtSpec.2.2 c x hx, fun x hx y hy => hExtSpec.2.1 x y hx hy⟩
  have hModelInFixedPolar : InFixedPolar (E.piSuffixProd F.σ F.r F.X.baseCoord7) :=
    hFixedPolarClosed.coneSum fun j _ => hFixedPolarClosed.smul _ _ (polar_partitionElement (hPairVNondeg.1.of_determined (hres j)))
  have hBoxProperty : InFixedPolar F.digitPartitionSum := hFixedPolarClosed.box _ hModelInFixedPolar _ (hFixedPolarClosed.smul _ _ (polar_partitionElement hV.1))
  have hTransferEstimate := ZetaTheory.ImportedHeightTransferSite.b_box_add_gram_of_opposite E.S hu hu' hUCompat (hKLe _ hBoxProperty hBoxFixed2) (hKLe _ hBN hBFixed) hBoxProperty.mean2 hBN.mean2
  have hip : pairing2 F.B ((F.σ 0).toNNReal • partitionValue E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.isDense E.w.toExt
    rw [MetricCone2.inner_smul_right2, (gram_pair_of_indep_fixed hPairIndepA hBFixed).2, mul_zero]
  rw [show augmentedDescentSum F = F.digitPartitionSum ⊞₂ (F.σ 0).toNNReal • partitionValue E.w.W F.X.A from rfl, hTransferEstimate, hip, add_zero]

end ZetaTheory.ZeroDensityData2.DescentStepComparison

end
