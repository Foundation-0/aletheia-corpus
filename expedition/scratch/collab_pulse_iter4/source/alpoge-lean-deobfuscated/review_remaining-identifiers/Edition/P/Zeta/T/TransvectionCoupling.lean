/- Reading edition
Shows that applying a bounded transvection driven by Z keeps the pair nondegenerate and
changes the lift by κ(Z) except with probability at most |D|·b/q.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.TransvectionCoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L}

theorem translation_nondegenerate_lift_bound {q : ℕ} [NeZero q] (X : SampleDomain → ResidueVector w.D q) {Δ : Type} [Fintype Δ] (Z : SampleDomain → Δ)
    (hXZ : Uniform2 (pair2 X Z)) (integerShift : Δ → 𝓞 L) {degreeBound19 : ℕ} (hB : ∀ δ, maxCoordAbs (w.galoisConjugateBasis 1) (integerShift δ) ≤ degreeBound19) :
    Uniform2 (pair2 (w.shiftByIntegralVector 1 X (integerShift ∘ Z)) Z) ∧
      prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 X (integerShift ∘ Z)) o ≠ w.galoisIntegerLift 1 X o + integerShift (Z o)) ≤ Fintype.card w.D * degreeBound19 / q := by
  obtain ⟨hX, hZNondeg, hXZIndep⟩ := nondegenerate_pair_iff.mp hXZ
  have hs := Indep.shearMatrix hX hXZIndep fun δ => Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) q (integerShift δ))
  refine ⟨nondegenerate_pair_iff.mpr ⟨hs.1, hZNondeg, hs.2⟩, ?_⟩
  exact prob_integerLift_shift_ne_le (w.galoisConjugateBasis 1) hX (t := fun o => integerShift (Z o))
    (hXZIndep.mono (Locality.factors_through_self X) fun _ _ h => congrArg integerShift h) fun o => hB (Z o)

end ZetaTheory.RealizationSystem.TransvectionCoupling

end
