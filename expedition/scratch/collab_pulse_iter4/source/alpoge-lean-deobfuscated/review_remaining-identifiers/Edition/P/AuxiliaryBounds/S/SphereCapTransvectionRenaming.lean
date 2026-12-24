/- Reading edition
Realizes integer transvections by invertible renamings, establishes equivariance of model
points and residue mixtures, and bounds the probability of integer lift errors.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.S.SingleCoordinateReductionStability
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.TransvectionRenaming
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_rename_transvection_pair (w : Setup2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : ℤ) :
    ∃ g : RenamingGroup, rename2 g (X x) = w.shiftByIntegralVector 1 (X x) (fun o => (u : 𝓞 L) * w.galoisIntegerLift 1 (X y) o) ∧
      rename2 g⁻¹ (X x) = w.shiftByIntegralVector 1 (X x) (fun o => (-u : 𝓞 L) * w.galoisIntegerLift 1 (X y) o) ∧
      ∀ γ, γ ≠ x → rename2 g (X γ) = X γ ∧ rename2 g⁻¹ (X γ) = X γ := by
  let Z : SampleDomain → (∀ γ : {γ // γ ≠ x}, ResidueVector w.D (AlgNumbers γ)) := fun o γ => X γ o
  have hsplit : Uniform2 (pair2 (X x) Z) := nondegenerate_comp_equiv hX (Equiv.piSplitAt x fun γ => ResidueVector w.D (AlgNumbers γ))
  obtain ⟨hSplitFst, -, hind⟩ := nondegenerate_pair_iff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, ResidueVector w.D (AlgNumbers γ)) → ResidueVector w.D (AlgNumbers x) ≃ ResidueVector w.D (AlgNumbers x) := fun z =>
    Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) (AlgNumbers x) ((u : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_renaming_conditional_perm hSplitFst hind e
  have hinv : ∀ o, (g⁻¹ : RenamingGroup).1.symm o = g.1 o := fun o => rfl
  refine ⟨g, by rw [hg1]; rfl, ?_, fun γ hγ => ⟨?_, ?_⟩⟩
  · funext o
    have h1 : X x o = X x (g.1 o) + coordReduce (w.galoisConjugateBasis 1) (AlgNumbers x) ((u : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (X y (g.1 o))) := by
      have := congrFun hg1 (g.1 o)
      simpa [rename2, Function.comp, e, Z] using this
    have h2 : X y o = X y (g.1 o) := by
      have := congrFun (congrFun hg2 (g.1 o)) ⟨y, hxy.symm⟩
      simpa [rename2, Function.comp, Z] using this
    show X x ((g⁻¹ : RenamingGroup).1.symm o) = X x o + coordReduce (w.galoisConjugateBasis 1) (AlgNumbers x) ((-u : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (X y o))
    rw [hinv, h1, h2, neg_mul, ← coordReduceHom_apply, ← coordReduceHom_apply, map_neg, add_neg_cancel_right]
  · funext o
    exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩
  · funext o
    have := congrFun (congrFun hg2 (g.1 o)) ⟨γ, hγ⟩
    show X γ ((g⁻¹ : RenamingGroup).1.symm o) = X γ o
    rw [hinv]
    simpa [rename2, Function.comp, Z] using this.symm

theorem smul_point_to_model_of_rename {w : Setup2 L} {sc : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
    (X X' : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : ∀ γ, Uniform2 (X γ)) (g : RenamingGroup) (hg : ∀ γ, rename2 g (X γ) = X' γ) :
    g • Λ.point2 X = Λ.point2 X' := by
  show g • coneSum Finset.univ (fun γ => Λ.part γ (X γ)) = coneSum Finset.univ (fun γ => Λ.part γ (X' γ))
  rw [smul_finset_box_sum]
  congr 1
  funext γ
  rw [Λ.eqv γ g (X γ) (hX γ), hg γ]

theorem smul_mixRows_residueLiftMap (w : Setup2 L) (p : Place2 L) {κ : Type} [Fintype κ] {moduli : κ → ℕ} [∀ α, NeZero (moduli α)]
    (pointAt2 : ∀ α, SampleDomain → ResidueVector w.D (moduli α)) (hXs : ∀ α, Uniform2 (pointAt2 α)) (t : κ → ℝ≥0) (g : RenamingGroup) :
    g • mixRows w.W (fun α => residueLiftMap p (pointAt2 α)) t = mixRows w.W (fun α => residueLiftMap p (rename2 g (pointAt2 α))) t := by
  unfold mixRows
  rw [smul_finset_box_sum]
  congr 1
  funext α
  have hloc : Loc (residueLiftMap p (pointAt2 α)) := by
    obtain ⟨I, hI⟩ := (hXs α).1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lift2 (w.galoisConjugateBasis 1) z)) (hI h)⟩
  rw [smul_comm, smul_partitionElement g hloc]
  rfl

theorem prob_lift_transvection_ne_add_le (w : Setup2 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : SampleDomain → ResidueVector w.D q}
    {Y : SampleDomain → ResidueVector w.D q'} (hXY : Uniform2 (pair2 X Y)) (u : ℤ) :
    prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 X (fun o => (u : 𝓞 L) * w.galoisIntegerLift 1 Y o)) o ≠ w.galoisIntegerLift 1 X o + (u : 𝓞 L) * w.galoisIntegerLift 1 Y o) ≤
      (Fintype.card w.D : ℝ) * u.natAbs * q' / q := by
  have hX : Uniform2 X := (nondegenerate_pair_iff.1 hXY).1
  have ht : Indep X (fun o => (u : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (Y o)) :=
    (nondegenerate_pair_iff.1 hXY).2.2.mono (factors_through_self X) (fun a b h => by simp only [h])
  have hB : ∀ o, maxCoordAbs (w.galoisConjugateBasis 1) ((u : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (Y o)) ≤ u.natAbs * q' := by
    intro o
    refine Finset.sup_le fun j _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_integerLift, smul_eq_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ ((Int.natAbs_natCast _).trans_le (ZMod.val_lt (Y o j)).le)
  refine (prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) hX ht hB).trans (le_of_eq ?_)
  push_cast
  ring

theorem ncard_range_le_pow_card (w : Setup2 L) (p : Place2 L) (f : SampleDomain → algClosureZMod p.1.P) (hf : ∀ o, f o ∈ Set.range p.1.ι) :
    (Set.range f).ncard ≤ underlyingPrime p ^ Fintype.card w.D := by
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.2.ne_zero⟩
  let F : (w.D → ZMod (p.1.P : ℕ)) → algClosureZMod p.1.P :=
    fun v => ∑ j, ZMod.castHom (dvd_refl _) (algClosureZMod p.1.P) (v j) * p.1.ι (w.ω j)
  have hsub : Set.range f ⊆ Set.range F := by
    rintro _ ⟨o, rfl⟩
    obtain ⟨a, ha⟩ := hf o
    refine ⟨fun j => ((w.ω.repr a j : ℤ) : ZMod (p.1.P : ℕ)), ?_⟩
    rw [← ha]
    conv_rhs => rw [← w.ω.sum_repr a]
    simp [F, map_sum, zsmul_eq_mul]
  calc (Set.range f).ncard ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (Set.finite_range F)
    _ ≤ (Set.univ : Set (w.D → ZMod (p.1.P : ℕ))).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = underlyingPrime p ^ Fintype.card w.D := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

end ZeroEstimates.Field.Quantitative2.LowerBound.TransvectionRenaming
