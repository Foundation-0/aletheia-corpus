/- Reading edition
Shows that the Gram pairing of reduced transvected model data with the reduced original
model equals the pairing of the corresponding reduced auxiliary family against the same
original model.
-/

module
public import P.AuxiliaryBounds.M.ModulusSwitchingAndTransvection
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_transvected_reduction_eq {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.IsAdmissibleModulus2 (AlgNumbers (pos α))) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω)
    (hJointNondeg4 : Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) fun α => X (pos α)))
             (w.restrictValue p (Λ.point2 (transvectSelectedRows w X pos W))) =
      pairing2 (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) (transvectedFamily w X pos W)))
        (w.restrictValue p (Λ.point2 X)) := by
  classical
  obtain ⟨hNondegX, hNondegW, hIndepXW⟩ := nondegenerate_pair_iff.mp hJointNondeg4
  have hNondegEachX : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.mp hNondegX).1
  let shiftMap : (κ → ResidueVector w.D ω) → ∀ γ, ResidueVector w.D (AlgNumbers γ) := fun u γ =>
    if h : ∃ α, pos α = γ then coordReduce (w.galoisConjugateBasis 1) (AlgNumbers γ) (lift2 (w.galoisConjugateBasis 1) (u h.choose)) else 0
  obtain ⟨g, hg, hgSpec⟩ := exists_renaming_conditional_perm hNondegX hIndepXW fun u => Equiv.addRight (shiftMap u)
  have hRenameX : ∀ γ, rename2 g (X γ) = transvectSelectedRows w X pos W γ := by
    intro γ
    funext o
    have h1 : rename2 g (X γ) o = X γ o + shiftMap (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold transvectSelectedRows
    simp only [shiftMap]
    split_ifs with h
    · rfl
    · exact add_zero _
  have hRenameW : ∀ α, rename2 g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun hgSpec o) α
  have hRenameAtPos : ∀ α, rename2 g (transvectedFamily w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = shiftByElement (w.galoisConjugateBasis 1) (X (pos α) o) (lift2 (w.galoisConjugateBasis 1) (W α o)) := by
      have h := congrFun (hRenameX (pos α)) o
      rw [show transvectSelectedRows w X pos W (pos α) = w.shiftByIntegralVector 1 (X (pos α)) (w.galoisIntegerLift 1 (W α)) by
        unfold transvectSelectedRows; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (hRenameW α) o
    show shiftByElement (w.galoisConjugateBasis 1) (X (pos α) (g.1.symm o)) (-lift2 (w.galoisConjugateBasis 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [shiftByElement]
    rw [add_assoc, ← coordReduce_add, add_neg_cancel, coordReduce_zero, add_zero]
  have hUf : ∀ α, Uniform2 (transvectedFamily w X pos W α) := by
    intro α
    have h : rename2 g⁻¹ (X (pos α)) = transvectedFamily w X pos W α := by
      rw [← hRenameAtPos α]
      funext o
      simp [rename2, Equiv.Perm.inv_def]
    rw [← h]
    exact (hNondegEachX (pos α)).rename2 g⁻¹
  have hu : g • K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) (transvectedFamily w X pos W) =
      K.U.sumAdmissibleExtensions (fun α => AlgNumbers (pos α)) (K.extension_of_admissible_moduli hpos) fun α => X (pos α) := by
    simp only [Setup2.UniformScaleFamily.sumAdmissibleExtensions, smul_finset_box_sum]
    congr 1
    funext α
    rw [Setup2.RationalApproximantFamily.eqv _ g _ (hUf α), hRenameAtPos α]
  have hSmulModelEq : g • Λ.point2 X = Λ.point2 (transvectSelectedRows w X pos W) := by
    simp only [Setup2.StructuralData.point2, smul_finset_box_sum]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (hNondegEachX γ), hRenameX γ]
  rw [← hu, ← hSmulModelEq, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, LocalExpansionData.reduce_action, LocalExpansionData.reduce_action, EquivariantModel.inner_actOn]

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
