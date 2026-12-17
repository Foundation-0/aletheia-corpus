/- Reading edition
Realizes a shifted coordinate update by renaming, transfers the action to two model
points, and recovers the original coordinate and points at the base parameter.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSwapSetup
public import P.AuxiliaryBounds.T.TransvectionRenamingSymmetry
public import P.AuxiliaryBounds.R.RestrictedNondegeneracy
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.ShiftedCoordinateRenaming

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound
  ZeroEstimates.Field.Quantitative2.LowerBound.TwoCoordinateReindexing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} {Λ : w.StructuralData sc ν AlgNumbers a tolerance2}
  {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : SwapHypotheses K AlgNumbers a tolerance2 Λ X x y lo hi pos α₀ lo' hi'} {automorphism : L ≃ₐ[ℚ] L} (construction3 : ShiftedModelComparison I automorphism)

theorem exists_rename_shifted_update (v : construction3.C) : ∃ g : RenamingGroup, ∀ γ, rename2 g (X γ) = Function.update X x (construction3.D.shiftedX v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := construction3.hD
  obtain ⟨g, hg1, hg2⟩ := TransvectionSymmetry.exists_rename_transvection_pair w X I.exists_uniform_multiplier_of_lifts I.hxy (construction3.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [CapData.shiftedX, CapData.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem nondegenerate_shifted_x (v : construction3.C) : Uniform2 (construction3.D.shiftedX v) := by
  obtain ⟨g, hg⟩ := exists_rename_shifted_update construction3 v
  have h := Uniform2.rename2 (TransvectionSymmetry.nondegenerate_component4 w X I.exists_uniform_multiplier_of_lifts x) g
  rwa [hg, Function.update_self] at h

theorem loc_shifted_integer_lift (v : construction3.C) : Loc (w.galoisIntegerLift 1 (construction3.D.shiftedX v)) := (nondegenerate_shifted_x construction3 v).1.comp (lift2 (w.galoisConjugateBasis 1))

theorem exists_common_rename_model_points (v : construction3.C) : ∃ g : RenamingGroup, construction3.shiftedPointToModel v = g • Λ.point2 X ∧ construction3.shiftedModelPoint v = g • construction3.graded2.point2 X := by
  obtain ⟨g, hg⟩ := exists_rename_shifted_update construction3 v
  exact ⟨g, (TransvectionRenaming.smul_point_to_model_of_rename Λ X _ (TransvectionSymmetry.nondegenerate_component4 w X I.exists_uniform_multiplier_of_lifts) g hg).symm,
    (TransvectionRenaming.smul_point_to_model_of_rename construction3.graded2 X _ (TransvectionSymmetry.nondegenerate_component4 w X I.exists_uniform_multiplier_of_lifts) g hg).symm⟩

theorem shifted_x_at_base : construction3.D.shiftedX construction3.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := construction3.hD
  funext o
  simp [CapData.shiftedX, construction3.D.ul_base_zero, hXD, shiftByElement, ZeroEstimates.Field.coordReduce_zero]

theorem pulled_signature_at_base : construction3.shiftedPointToModel construction3.D.c₀ = Λ.point2 X := by
  unfold ShiftedModelComparison.shiftedPointToModel
  rw [shifted_x_at_base, Function.update_eq_self]

theorem graded_model_point_at_base : construction3.shiftedModelPoint construction3.D.c₀ = construction3.graded2.point2 X := by
  unfold ShiftedModelComparison.shiftedModelPoint
  rw [shifted_x_at_base, Function.update_eq_self]

theorem injective_update_of_not_mem_range2 (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.ShiftedCoordinateRenaming
