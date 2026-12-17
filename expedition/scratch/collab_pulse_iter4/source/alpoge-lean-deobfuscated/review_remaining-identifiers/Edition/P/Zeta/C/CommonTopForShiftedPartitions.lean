/- Reading edition
Constructs a common top filtration for all integral shifts determined by the second
auxiliary partition and establishes nondegeneracy of each shifted pair.
-/

module
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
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
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_common_top_for_shifts (w : Setup2 L) {cp : PermutingSymmetry w.toExt} {p : Place2 L} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) {T : ℝ} {N : ℕ}
    [NeZero N] {bound12 indexType2 : Type} [Fintype bound12] [Fintype indexType2] (X : SampleDomain → ResidueVector w.D N) (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2)
    (hNondeg25 : Uniform2 fun o => (X o, T₀ o, T₁ o)) (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T)
    (hCardScale : (Fintype.card bound12 : ℝ) ≤ Real.exp T) (hCardIdx : (Fintype.card indexType2 : ℝ) ≤ Real.exp T) (U : SampleDomain → 𝓞 L)
    (hU : determinedBy U T₁) :
    ∃ expansion5 : SignedDigitExpansion, norm2 (expansion5.top w.W) ^ 2 ≤ 3 * T ∧
      S.reduce2 (expansion5.top w.W) ⊞₂ S.reduce2 (expansion5.neg2 w.W) = 0 ∧
      ∀ u : 𝓞 L, Uniform2 (fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) ∧
        S.reduce2 (partitionValue w.W T₁) ⊞₂ S.reduce2 (partitionValue w.W fun o => (w.shiftByIntegralVector 1 X (fun o => u * U o) o, T₀ o)) =
          S.reduce2 (expansion5.top w.W) := by
  classical
  obtain ⟨expansion5, hNondegenerateRight, -⟩ := Uniform2.exists_representative_of_blocks hNondeg25 (FiniteProbability.indep_const_unit hNondeg25.1)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hTNonneg : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨expansion5, ?_, ?_, ?_⟩
  · rw [SignedDigitExpansion.Is.top hNondegenerateRight, normFromZero_partitionElement_sq hNondeg25.1]
    refine (ZeroEstimates.entropy_le_log_card hNondeg25.1).trans ?_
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
        exact mul_le_mul hNPowCardLeExpT (mul_le_mul hCardScale hCardIdx hCardIdxNonneg (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ResidueVector w.D N × bound12 × indexType2)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have hSmul := ZetaTheory.ImportedHeightTransferSite.is_opposite_reduce_smul_top_neg S expansion5 1
    simp only [one_smul] at hSmul
    exact hSmul
  · intro u
    have hE : Uniform2 (pair2 (fun o => (X o, T₀ o)) T₁) :=
      Locality.nondegenerate_comp_equiv hNondeg25 (Equiv.prodAssoc (ResidueVector w.D N) bound12 indexType2).symm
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
    have hP := (ZetaTheory.ImportedHeightTransferSite.reduced_pair_eq_boxAdd_and_gram_zero S (nondegenerate_pair_iff.2 ⟨hTOneNondegenerate, hShearNondegenerate, hShearIndep.symm⟩)).1
    rw [SignedDigitExpansion.Is.top hNondegenerateRight]
    refine hP.symm.trans (congrArg S.reduce2 (partitionElement_eq_of_refines ?_ ?_))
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

end ZetaTheory.SmallDigitFold
