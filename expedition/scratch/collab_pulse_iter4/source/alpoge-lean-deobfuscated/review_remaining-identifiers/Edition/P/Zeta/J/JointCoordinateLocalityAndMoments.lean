/- Reading edition
Derives locality and coordinate nondegeneracy from joint nondegeneracy and establishes
vanishing first moments for associated partitions, projected shifts and shifted pairs.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RefinedSetup

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

theorem joint_coordinates_loc {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) : Loc fun o => ((fun k => X k o), fun b => blockPoints b o) := h.1

theorem derived_coordinates_loc {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) : Loc fun o => fun k => R.transvectedInputs X blockPoints k o :=
  (R.joint_coordinates_loc h).comp fun v k => shiftByElement (Support2.w.galoisConjugateBasis 1) (v.1 k) (-lift2 (Support2.w.galoisConjugateBasis 1) (v.2 (R.pieceBlock k)))

theorem reduced_lifts_and_coordinates_loc {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) :
    Loc fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)), fun k => R.transvectedInputs X blockPoints k o) :=
  (R.joint_coordinates_loc h).comp fun v => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (lift2 (Support2.w.galoisConjugateBasis 1) (v.2 b))),
    fun k => shiftByElement (Support2.w.galoisConjugateBasis 1) (v.1 k) (-lift2 (Support2.w.galoisConjugateBasis 1) (v.2 (R.pieceBlock k))))

theorem coordinate_partition_first_moment_zero {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) : (R.coordinatePartition X blockPoints).mean2 = 0 :=
  InFixedPolar.mean2 (polar_partitionElement (R.derived_coordinates_loc h))

theorem joint_partition_first_moment_zero {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) : (R.jointCoordinatePartition X blockPoints).mean2 = 0 :=
  InFixedPolar.mean2 (polar_partitionElement (R.reduced_lifts_and_coordinates_loc h))

end ZetaTheory.RefinedSetup

namespace ZetaTheory.RefinedSetup

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

theorem in_fixed_polar_box_sum (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, InFixedPolar (y i)) : InFixedPolar (coneSum s y) := by
  show InFixedPolar ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, InFixedPolar (y i)) → InFixedPolar ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.isDense
      exact AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem primary_coordinate_nondegenerate {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    [NeZero Support2.q] (h : R.inputsNondegenerate X blockPoints) (k : R.ComponentIndex2) : Uniform2 (X k) := by
  have h1 : Uniform2 (pair2 (fun o k => X k o) (fun o b => blockPoints b o)) := h
  exact (nondegenerate_family_iff.1 (Locality.nondegenerate_fst_of_pair h1)).1 k

theorem projected_shift_first_moment_zero {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) (hT : ∀ k, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound (indicatorProfile2 Support2.a₀ (R.S k)))
    (hA : IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound Support2.q) : (R.gatheredBoxSum X).mean2 = 0 := by
  have := Support2.qNeZero
  apply InFixedPolar.mean2
  exact in_fixed_polar_box_sum Support2.w _ _ fun k _ => R.ℛ.outputNode (X k) (hT k) hA (R.primary_coordinate_nondegenerate h k)

end ZetaTheory.RefinedSetup

namespace ZetaTheory.RefinedSetup

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
  (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

theorem block_coordinate_nondegenerate {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    [NeZero Support2.q] (h : R.inputsNondegenerate X blockPoints) (b : Fin Support2.I) : Uniform2 (blockPoints b) := by
  have h1 : Uniform2 (pair2 (fun o k => X k o) (fun o b => blockPoints b o)) := h
  exact (nondegenerate_family_iff.1 (Locality.nondegenerate_snd_of_pair h1)).1 b

theorem shifted_pair_first_moment_zero {X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q} {blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'}
    (h : R.inputsNondegenerate X blockPoints) (h1 : 1 ≤ Support2.exponentBound) (h2 : Support2.exponentBound ≤ R.sc'.n) (hA : IsAdmissibleExtension Support2.w R.sc' Support2.exponentBound R.q')
    (p : R.supp) (v : Fin Support2.I → ZeroDensityData2.WeightProfile L)
    (hWitness : ∀ b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v b)) : (R.boxWithWeightedPartition p.1 p.2 v X blockPoints).mean2 = 0 := by
  have := Support2.qNeZero
  apply InFixedPolar.mean2
  refine (Ext.polar_weighted_box Support2.w.toLocalExpansionData.toExt).2.1 _ _ ?_ ((polar_partitionElement (R.derived_coordinates_loc h)).smul _)
  refine in_fixed_polar_box_sum Support2.w _ _ fun b _ => ?_
  have hT : ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound ((R.L' p).weight3 (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).width_params_exist, (R.L' p).hAdmit, (hWitness b).2.2.2.1⟩
  exact (R.ℛ.outputNode (blockPoints b) hT hA (R.block_coordinate_nondegenerate h b)).smul _

end ZetaTheory.RefinedSetup
