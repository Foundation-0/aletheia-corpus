/- Reading edition
Shows that weighted sums of local partition elements have zero first moment and bounds a
mixed lift Busemann pairing using residue reduction and the centered norm.
-/

module
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.R.ResidueLiftPointMap
public import P.ZeroEstimates.S.ScaledFiltrationPlacePairingBounds
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.MixedPartitionMoments
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates

theorem first_moment_mix_rows_eq_zero {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, SampleDomain → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (mixRows W Z t).mean2 = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.mean2 = 0) → (l.foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, Filtration2.degree_box, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold mixRows coneSum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [Filtration2.degree_smul, ZeroEstimates.firstMoment_partitionElement W (hL j), mul_zero]

end ZeroEstimates.Field.Quantitative2.LowerBound.MixedPartitionMoments

namespace ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem busemann_mixed_lift_le_scaled_gram (w : Setup2 L) (p : Place2 L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : Uniform2 fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (radius7 : ℝ≥0)
    (hst : s = radius7 • t) :
    (w.stageFactor p).b y ((w.stageFactor p).nu2 (mixedLiftPoint w p X s)) ≤
      radius7 * pairing2 (w.restrictValue p y) (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X α)) t) + 2 * norm2 y.center2 := by
  have hU := nondegenerate_family_iff.mp hX
  have hL : ∀ α, Loc (residueLiftMap p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (lift2 (w.galoisConjugateBasis 1) x)
  have hC : mutuallyIndep fun α => residueLiftMap p (X α) := mutuallyIndep_comp hU.2 fun _ x => p.1.ι (lift2 (w.galoisConjugateBasis 1) x)
  have hs : mixedLiftPoint w p X s = radius7 • mixedLiftPoint w p X t := by
    rw [hst]
    exact mix_rows_smul w.W radius7 t
  have hReduceEq : w.restrictValue p (mixedLiftPoint w p X t) = mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X α)) t :=
    reduceFiltration_mixRows w p hC hL t
  have hm : (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X α)) t).mean2 = 0 :=
    MixedPartitionMoments.first_moment_mix_rows_eq_zero _ hL t
  have hMassOne : AuxiliaryTheory.mass2 ((w.A.res p.1.P).M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (ZeroEstimates.Field.IntegralModelData.b_smul_le_gram_add_norm (w.res p) y (mixedLiftPoint w p X t) radius7).trans (le_of_eq ?_)
  change radius7 * pairing2 (w.restrictValue p y).center2 (w.restrictValue p (mixedLiftPoint w p X t)).center2 + 2 * norm2 y.center2 = _
  rw [hReduceEq, Filtration2.inner_truncation hMassOne, hm, mul_zero, sub_zero]

end ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
