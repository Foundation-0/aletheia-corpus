/- Reading edition
Shows partition elements are invariant under injective relabeling and that adding residue
lifts inside row mixing does not change the result after combining with the top element.
-/

module

public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.ZeroEstimates.I.IntegerLiftResidueFibers
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReductionOfMixedRows
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem partitionElement_comp_injective {K : Type} [Field K] (M : EquivariantModel K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : SampleDomain → Γ) : partitionValue M (fun o => f (Y o)) = partitionValue M Y :=
  partitionElement_eq_of_refines (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem mixRows_add_residueLift_top {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {blockX : SignedDigitExpansion} (hBX : blockX.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    mixRows w.W (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t ⊞₂ blockX.top w.W =
      mixRows w.W (fun α => residueLiftMap p (W α)) t ⊞₂ blockX.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.isDense
  obtain ⟨R, _, e, he⟩ := ZeroEstimates.Field.IntegerLiftResidues.exists_equiv_quotient_prod (w.galoisConjugateBasis 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : SampleDomain → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) (W α o)) with hEEq
  set Z : SampleDomain → ∀ α, ResidueVector w.D (AlgNumbers (pos α)) := fun o α => X (pos α) o with blockMatrix
  set f : (∀ α, ResidueVector w.D (AlgNumbers (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) (z α)) with hF4
  obtain ⟨-, hWNondeg, hIndepXW⟩ := nondegenerate_pair_iff.1 hG.nondegeneratePair
  have hENondeg : Uniform2 E := by
    have h1 := Locality.nondegenerate_comp_equiv hWNondeg
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : Uniform2 (pair2 (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (nondegenerate_pair_iff.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, hEEq]
    rwa [h4] at h3
  have hIndepEZ : Indep E Z := by
    refine hIndepXW.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [hEEq, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [blockMatrix, this]
  have hx := (ZeroEstimates.Field.Quantitative2.equivariant_polar_family_of_weights (h := w.toLocalExpansionData) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := ZeroEstimates.Field.Quantitative2.interp_le_partition (h := w.toLocalExpansionData) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := shift_eq_of_le_partition hx hle hENondeg hIndepEZ f
  rw [one_smul] at key
  have htop : blockX.top w.W = partitionValue w.W Z := SignedDigitExpansion.Is.top hBX
  rw [htop]
  have hl : mixRows w.W (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t =
      mixRows w.toLocalExpansionData.W (fun α o => (E o + f (Z o)) α) t := by
    unfold mixRows
    refine finsetBoxSum_congr fun α _ => ?_
    congr 1
    show partitionValue w.W (fun o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) = partitionValue w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [hEEq, hF4, blockMatrix, Pi.add_apply, map_add, RingHom.kerLift_mk, residueLiftMap, Setup2.galoisIntegerLift]
      exact add_comm _ _
    rw [this]
    exact partitionElement_comp_injective _ _ (RingHom.kerLift_injective _) _
  have hr : mixRows w.W (fun α => residueLiftMap p (W α)) t = mixRows w.toLocalExpansionData.W (fun α o => E o α) t := by
    unfold mixRows
    refine finsetBoxSum_congr fun α _ => ?_
    congr 1
    show partitionValue w.W (residueLiftMap p (W α)) = partitionValue w.W (fun o => E o α)
    have : residueLiftMap p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [hEEq, RingHom.kerLift_mk, residueLiftMap, Setup2.galoisIntegerLift]
    rw [this]
    exact partitionElement_comp_injective _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReductionOfMixedRows
