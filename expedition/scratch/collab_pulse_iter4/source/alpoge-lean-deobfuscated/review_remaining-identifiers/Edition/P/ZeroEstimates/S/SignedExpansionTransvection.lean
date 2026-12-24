/- Reading edition
Builds a signed digit expansion whose top layer has squared norm at most 3T and whose
reduced filtration matches that of a transvection applied to the given coordinates
together with an auxiliary label.
-/

module
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
public import P.ZeroEstimates.R.ReductionOfOppositeFiltrations
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.PairEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_signed_expansion_transvection (w : Setup2 L) (p : Place2 L) {T : ℝ} {N : ℕ} [NeZero N] {bound12 indexType2 : Type} [Fintype bound12]
    [Fintype indexType2] (X : SampleDomain → ResidueVector w.D N) (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2) (hJointNondeg6 : Uniform2 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (hCardLe52 : (Fintype.card bound12 : ℝ) ≤ Real.exp T)
    (hIdxCardLe : (Fintype.card indexType2 : ℝ) ≤ Real.exp T) (U : SampleDomain → 𝓞 L) (hU : determinedBy U T₁) :
    ∃ expansion5 : SignedDigitExpansion, norm2 (expansion5.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).restrictValue (expansion5.top w.W) ⊞₂ (w.res p).restrictValue (expansion5.neg2 w.W) = 0 ∧
      ∀ u : 𝓞 L, Uniform2 (fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).restrictValue (partitionValue w.W T₁) ⊞₂ (w.res p).restrictValue (partitionValue w.W fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).restrictValue (expansion5.top w.W) := by
  classical
  obtain ⟨expansion5, hNondegenerateRight, -⟩ := Uniform2.exists_representative_of_blocks hJointNondeg6 (FiniteProbability.indep_const_unit hJointNondeg6.1)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hTNonneg : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨expansion5, ?_, ?_, ?_⟩
  · rw [SignedDigitExpansion.Is.top hNondegenerateRight, normFromZero_partitionElement_sq hJointNondeg6.1]
    refine (ZeroEstimates.entropy_le_log_card hJointNondeg6.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ResidueVector w.D N × bound12 × indexType2)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hTNonneg]
    · have hNPowCardLeExpT : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos hNPos _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (ResidueVector w.D N × bound12 × indexType2) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_copy_sum]
        push_cast
        have hExpThree : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [hExpThree]
        have hCardIdxNonneg : (0 : ℝ) ≤ (Fintype.card indexType2 : ℝ) := by positivity
        exact mul_le_mul hNPowCardLeExpT (mul_le_mul hCardLe52 hIdxCardLe hCardIdxNonneg (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ResidueVector w.D N × bound12 × indexType2)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toLocalExpansionData.restrictValue p (expansion5.top w.W) ⊞₂ w.toLocalExpansionData.restrictValue p (expansion5.neg2 w.W) = 0
    rw [LowerBound.reduce_top, LowerBound.reduce_neg4, MetricCone.box_comm]
    exact DigitPartitions.neg_box_top2 expansion5
  · intro u
    have hE : Uniform2 (pair2 (fun o => (X o, T₀ o)) T₁) :=
      Locality.nondegenerate_comp_equiv hJointNondeg6 (Equiv.prodAssoc (ResidueVector w.D N) bound12 indexType2).symm
    obtain ⟨hPairNondegenerate, hTOneNondegenerate, hind⟩ := nondegenerate_pair_iff.1 hE
    let f : indexType2 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : indexType2 → (ResidueVector w.D N × bound12) ≃ (ResidueVector w.D N × bound12) := fun t =>
      (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N (u * f t))).prodCongr (Equiv.refl bound12)
    obtain ⟨hShearNondegenerate, hShearIndep⟩ := Indep.shearMatrix hPairNondegenerate hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, Setup2.shiftByIntegralVector, shiftByElement, hf o]
    rw [hY] at hShearNondegenerate hShearIndep
    refine ⟨hShearNondegenerate, ?_⟩
    show w.toLocalExpansionData.restrictValue p (partitionValue w.W T₁) ⊞₂ w.toLocalExpansionData.restrictValue p (partitionValue w.W fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) =
      w.toLocalExpansionData.restrictValue p (expansion5.top w.W)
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

end ZeroEstimates.Field.Quantitative2.PairEstimates
