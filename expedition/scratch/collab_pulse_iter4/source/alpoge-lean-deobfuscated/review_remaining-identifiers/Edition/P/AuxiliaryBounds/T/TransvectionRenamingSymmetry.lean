/- Reading edition
Shows that for a nondegenerate family of digit vectors, some renaming acts on one
coordinate as a transvection by another while fixing the rest. Each member is
nondegenerate, and the norm is renaming-invariant.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTransvectionRenaming

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.TransvectionSymmetry

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_rename_transvection_pair (w : Setup2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : RenamingGroup, rename2 g (X x) = w.shiftByIntegralVector 1 (X x) (fun o => u * w.galoisIntegerLift 1 (X y) o) ∧
      ∀ γ, γ ≠ x → rename2 g (X γ) = X γ := by
  let Z : SampleDomain → (∀ γ : {γ // γ ≠ x}, ResidueVector w.D (AlgNumbers γ)) := fun o γ => X γ o
  have hsplit : Uniform2 (pair2 (X x) Z) := nondegenerate_comp_equiv hX (Equiv.piSplitAt x fun γ => ResidueVector w.D (AlgNumbers γ))
  obtain ⟨hSplitFst, -, hind⟩ := nondegenerate_pair_iff.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, ResidueVector w.D (AlgNumbers γ)) → ResidueVector w.D (AlgNumbers x) ≃ ResidueVector w.D (AlgNumbers x) := fun z =>
    Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) (AlgNumbers x) (u * lift2 (w.galoisConjugateBasis 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_renaming_conditional_perm hSplitFst hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem nondegenerate_component4 (w : Setup2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 fun o γ => X γ o) (x : ν) : Uniform2 (X x) :=
  (nondegenerate_pair_iff.1 (nondegenerate_comp_equiv hX (Equiv.piSplitAt x fun γ => ResidueVector w.D (AlgNumbers γ)))).1

theorem normFromZero_smul_eq {w : Setup2 L} (g : RenamingGroup) (y : w.W.M.F) : norm2 (g • y) = norm2 y := by
  have h := inner_smul_smul2 g y y
  rw [inner_self, inner_self] at h
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h

end ZeroEstimates.Field.Quantitative2.LowerBound.ShiftedModelComparison.TransvectionSymmetry
