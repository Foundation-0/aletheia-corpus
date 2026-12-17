/- Reading edition
Bounds the squared norm of a weighted reduced residue mixture by the number of mixed
coordinates times the logarithm of the residue field size, for nondegenerate families and
weights at most one.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.MixtureNormBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reducedResidueMixture_norm_sq_le (w : Setup2 L) (p : Place2 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ))
    (hX : Uniform2 (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    norm2 (reducedResidueMixture w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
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
  have hKP : ∃ a : algClosureZMod p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : norm2 (reducedResidueMixture w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (residueLiftMap p (X (pos α))) := by
    rw [← inner_self]
    exact gram_mixed_rows (w.A.res p.1.P) hKP hC hC.1 t t
  have hKerNeBot : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := natCast_mem_ker p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ hKerNeBot
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (residueLiftMap p (X (pos α))) ≤ q := by
    intro α
    let Y : SampleDomain → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (lift2 (w.galoisConjugateBasis 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift2 (w.galoisConjugateBasis 1) x))
    have hRelY : determinedBy (residueLiftMap p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (entropy_le_of_measurable hY hRelY).trans (ZeroEstimates.entropy_le_log_card hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (residueLiftMap p (X (pos α))) := entropy_nonneg _
  have htNonneg : (0 : ℝ) ≤ t α := (t α).2
  have htLeOne : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have htSqLeOne : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (residueLiftMap p (X (pos α))) ≤ 1 * H (residueLiftMap p (X (pos α))) :=
        mul_le_mul_of_nonneg_right htSqLeOne h0
    _ ≤ q := by rw [one_mul]; exact hH α

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.MixtureNormBound
