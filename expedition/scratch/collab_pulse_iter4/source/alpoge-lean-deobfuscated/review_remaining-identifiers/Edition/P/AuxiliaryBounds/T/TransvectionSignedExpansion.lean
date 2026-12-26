/- Reading edition
Finds a signed digit expansion with small top norm whose reduction equals the sum of
reductions of a partition element and a transvected configuration.
-/

module
public import P.AuxiliaryBounds.I.IntegerShiftWitnessForHeightBounds
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ProfilePerturbation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_signed_expansion_transvection (w : Setup2 L) (p : Place2 L) {T : ℝ} {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes]
    [Fintype Grid] (X : SampleDomain → ResidueVector w.D N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid) (hJointNondeg6 : Uniform2 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (hCardLe52 : (Fintype.card Nodes : ℝ) ≤ Real.exp T)
    (hIdxCardLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (U : SampleDomain → 𝓞 L) (hU : determinedBy U T₁) :
    ∃ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).restrictValue (hSignedDigits.top w.W) ⊞₂ (w.res p).restrictValue (hSignedDigits.neg2 w.W) = 0 ∧
      ∀ u : 𝓞 L, Uniform2 (fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).restrictValue (partitionValue w.W T₁) ⊞₂ (w.res p).restrictValue (partitionValue w.W fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).restrictValue (hSignedDigits.top w.W) := by
  classical
  obtain ⟨hSignedDigits, hNondegenerateRight, -⟩ := Uniform2.exists_representative_of_blocks hJointNondeg6 (FiniteProbability.indep_const_unit hJointNondeg6.1)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hTNonneg : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨hSignedDigits, ?_, ?_, ?_⟩
  · rw [SignedDigitExpansion.Is.top hNondegenerateRight, normFromZero_partitionElement_sq hJointNondeg6.1]
    refine (ZeroEstimates.entropy_le_log_card hJointNondeg6.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ResidueVector w.D N × Nodes × Grid)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hTNonneg]
    · have hNPowCardLeExpT : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos hNPos _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (ResidueVector w.D N × Nodes × Grid) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_copy_sum]
        push_cast
        have hExpThree : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hExpThree]
        have hCardIdxNonneg : (0 : ℝ) ≤ (Fintype.card Grid : ℝ) := by positivity
        exact mul_le_mul hNPowCardLeExpT (mul_le_mul hCardLe52 hIdxCardLe hCardIdxNonneg (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ResidueVector w.D N × Nodes × Grid)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toLocalExpansionData.restrictValue p (hSignedDigits.top w.W) ⊞₂ w.toLocalExpansionData.restrictValue p (hSignedDigits.neg2 w.W) = 0
    rw [LowerBound.reduce_top, LowerBound.reduce_neg4, MetricCone.box_comm]
    exact DigitPartitions.neg_box_top2 hSignedDigits
  · intro u
    have hE : Uniform2 (pair2 (fun o => (X o, T₀ o)) T₁) :=
      Locality.nondegenerate_comp_equiv hJointNondeg6 (Equiv.prodAssoc (ResidueVector w.D N) Nodes Grid).symm
    obtain ⟨hPairNondegenerate, hTOneNondegenerate, hind⟩ := nondegenerate_pair_iff.1 hE
    let f : Grid → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : Grid → (ResidueVector w.D N × Nodes) ≃ (ResidueVector w.D N × Nodes) := fun t =>
      (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N (u * f t))).prodCongr (Equiv.refl Nodes)
    obtain ⟨hShearNondegenerate, hShearIndep⟩ := Indep.shearMatrix hPairNondegenerate hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, Setup2.shiftByIntegralVector, shiftByElement, hf o]
    rw [hY] at hShearNondegenerate hShearIndep
    refine ⟨hShearNondegenerate, ?_⟩
    show w.toLocalExpansionData.restrictValue p (partitionValue w.W T₁) ⊞₂ w.toLocalExpansionData.restrictValue p (partitionValue w.W fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) =
      w.toLocalExpansionData.restrictValue p (hSignedDigits.top w.W)
    rw [LowerBound.reduce_partitionElement _ p hTOneNondegenerate.1, LowerBound.reduce_partitionElement _ p hShearNondegenerate.1, SignedDigitExpansion.Is.top hNondegenerateRight, LowerBound.reduce_partitionElement _ p hJointNondeg6.1,
      ← (partitionElement_pair_of_indep (W := w.A.res p.1.P) hShearIndep.symm).1]
    apply partitionElement_eq_of_refines
    · intro o o' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [Setup2.shiftByIntegralVector, shiftByElement, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [Setup2.shiftByIntegralVector, shiftByElement, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end ZeroEstimates.Field.Quantitative2.ProfilePerturbation
