/- Reading edition
Bounds the norm of the reduced pair partition point by 2·Z^κ under the paired setup
hypothesis when the modulus factors as N times a power of P.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.FibreGatherEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_reducedPairPartition_le (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (matrixBlock : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (integerShift : ℕ) (hF : E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints) (r N : ℕ)
    (hq : q' = N * E.P ^ r) : norm2 (E.reducedPairPartition matrixBlock N X blockPoints) ≤ 2 * E.Z ^ integerShift := by
  obtain ⟨hm1, hMoment, hU, -, -, hModel, hMomentAux, -⟩ := hF
  have hcard : ∀ (n : ℕ) [NeZero n], Fintype.card (ResidueVector E.w.D n) = n ^ Fintype.card E.w.D := by
    intro n _
    simp only [ResidueVector, Fintype.card_fun, ZMod.card]
  have hRelationNondegenerate : Uniform2 (fun o => fun b => blockPoints b o) :=
    nondegenerate_snd_of_pair (E := fun o => fun k => X k o) (E' := fun o => fun b => blockPoints b o) hU
  have eA : (fun o => fun k => E.shiftByLift matrixBlock X blockPoints k o) =
      (fun u : (κ → ResidueVector E.w.D q) × (ι → ResidueVector E.w.D q') =>
        fun k => shiftByElement (E.w.galoisConjugateBasis 1) (u.1 k) (-lift2 (E.w.galoisConjugateBasis 1) (u.2 (matrixBlock k)))) ∘
        (fun o => ((fun k => X k o), fun b => blockPoints b o)) := rfl
  have hTransformedFamilyEq : (fun o => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)) =
      (fun t : ι → ResidueVector E.w.D q' => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (lift2 (E.w.galoisConjugateBasis 1) (t b))) ∘
        (fun o => fun b => blockPoints b o) := rfl
  have hA : Loc (fun o => fun k => E.shiftByLift matrixBlock X blockPoints k o) := by
    rw [eA]; exact Loc.comp hU.1 _
  have hN : Loc (fun o => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)) := by
    rw [hTransformedFamilyEq]; exact Loc.comp hRelationNondegenerate.1 _
  have hTransformedEntropy : H (fun o => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)) ≤ E.entropyBudget ι q' := by
    have hf : determinedBy (fun o => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)) (fun o => fun b => blockPoints b o) := by
      rw [hTransformedFamilyEq]
      exact fun ω ω' h =>
        congrArg (fun t : ι → ResidueVector E.w.D q' => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (lift2 (E.w.galoisConjugateBasis 1) (t b))) h
    refine (entropy_le_of_measurable hRelationNondegenerate.1 hf).trans (le_of_eq ?_)
    rw [hRelationNondegenerate.H, ZeroDensityData2.entropyBudget, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hOutputEntropy : H (fun o => fun k => E.shiftByLift matrixBlock X blockPoints k o) ≤ E.entropyBudget κ q := by
    obtain ⟨I, hI⟩ := id hA
    rw [entropy_eq_local_entropy hI]
    refine (FiniteEntropy.entropy_le_log_card _).trans (le_of_eq ?_)
    rw [ZeroDensityData2.entropyBudget, Fintype.card_fun, hcard]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  have hsq : norm2 (E.reducedPairPartition matrixBlock N X blockPoints) ^ 2 ≤ 2 * E.Z ^ integerShift := by
    have e : E.reducedPairPartition matrixBlock N X blockPoints = partitionValue E.w.W (pair2 (fun o => fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o))
        (fun o => fun k => E.shiftByLift matrixBlock X blockPoints k o)) := rfl
    rw [e, normFromZero_partitionElement_sq (Loc.pair2 hN hA)]
    linarith [joint_entropy_le_add hN hA]
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hm1) hMoment
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ integerShift := one_le_pow₀ hOneLeZ
  by_contra hc
  push_neg at hc
  have h2 := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 2 * E.Z ^ integerShift) hc
  nlinarith

end ZetaTheory.FibreGatherEstimates

end
