/- Reading edition
Shows that mixing the residue lifts of a nondegenerate family of random digit vectors,
with arbitrary nonnegative weights at injectively chosen positions, yields an element in
the adapted path range of the expansion data.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.F.FieldMixedRowsAndAdaptedPaths
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.AdaptedRange
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mixRows_mem_adapted_range (w : Setup2 L) (p : Place2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgNumbers γ)] (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    InAdaptedPathRange w.toLocalExpansionData (mixRows w.W (fun α => residueLiftMap p (X (pos α))) s) := by
  classical
  let r : (∀ γ, ResidueVector w.D (AlgNumbers γ)) →+ (∀ α : κ, ResidueVector w.D (AlgNumbers (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : ResidueVector w.D (AlgNumbers (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : Uniform2 fun o (α : κ) => X (pos α) o := hX.comp (uniform_fibers_surjective_add_hom r hr)
  have hI : mutuallyIndep fun α => X (pos α) := (nondegenerate_family_iff.mp hU).2
  have hC : mutuallyIndep fun α => residueLiftMap p (X (pos α)) :=
    mutuallyIndep_comp hI (fun _ x => p.1.ι (lift2 (w.galoisConjugateBasis 1) x))
  exact mixRows_mem_adapted_path_range (h := w.toLocalExpansionData) _ hC s

end ZeroEstimates.Field.Quantitative2.LowerBound.AdaptedRange
