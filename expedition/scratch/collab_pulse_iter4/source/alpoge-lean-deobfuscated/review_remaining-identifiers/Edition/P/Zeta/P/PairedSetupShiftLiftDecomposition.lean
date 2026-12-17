/- Reading edition
Proves that in a paired setup the base family and shifted lifts are jointly nondegenerate
and each lifted map is determined by and approximately additive in its base and shift
components.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.M.ModularVectorCouplingsAndTranslations
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem coordinateVectors (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (matrixBlock : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') (integerShift : ℕ) (hF : E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints) :
    Uniform2 (fun o => ((fun b => blockPoints b o), fun k => E.shiftByLift matrixBlock X blockPoints k o)) ∧
    ∀ k : κ, determinedBy (X k) (pair2 (blockPoints (matrixBlock k)) (E.shiftByLift matrixBlock X blockPoints k)) ∧
      prob (fun o => E.w.galoisIntegerLift 1 (X k) o ≠ E.w.galoisIntegerLift 1 (blockPoints (matrixBlock k)) o + E.w.galoisIntegerLift 1 (E.shiftByLift matrixBlock X blockPoints k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, prob (fun o => E.upper_companion r (X k) o ≠ E.upper_companion r (blockPoints (matrixBlock k)) o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, hXSpec, -, -⟩ := hF
  have hA : ∀ k o, E.shiftByLift matrixBlock X blockPoints k o =
      X k o + coordReduce (E.w.galoisConjugateBasis 1) q (-lift2 (E.w.galoisConjugateBasis 1) (blockPoints (matrixBlock k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → ResidueVector E.w.D q') → κ → ResidueVector E.w.D q :=
      fun coords k => coordReduce (E.w.galoisConjugateBasis 1) q (-lift2 (E.w.galoisConjugateBasis 1) (coords (matrixBlock k)))
    let e : (κ → ResidueVector E.w.D q) × (ι → ResidueVector E.w.D q') ≃ (ι → ResidueVector E.w.D q') × (κ → ResidueVector E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact Locality.nondegenerate_comp_equiv hU e
  · have hPairNondeg : Uniform2 (pair2 (X k) (blockPoints (matrixBlock k))) := by
      have h := Locality.nondegenerate_comp_equiv hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => ResidueVector E.w.D q)
          (Equiv.piSplitAt (matrixBlock k) fun _ => ResidueVector E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact Locality.nondegenerate_fst_of_pair h
    have hB : ∀ c : ResidueVector E.w.D q', maxCoordAbs (E.w.galoisConjugateBasis 1) ((fun c => -lift2 (E.w.galoisConjugateBasis 1) c) c) ≤ q' := by
      intro c
      have h := maxCoordAbs_integerLift_lt (E.w.galoisConjugateBasis 1) c
      have he : maxCoordAbs (E.w.galoisConjugateBasis 1) (-lift2 (E.w.galoisConjugateBasis 1) c) = maxCoordAbs (E.w.galoisConjugateBasis 1) (lift2 (E.w.galoisConjugateBasis 1) c) := by
        unfold maxCoordAbs; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := ZetaTheory.RealizationSystem.translation_nondegenerate_lift_bound (X k) (blockPoints (matrixBlock k)) hPairNondeg (fun c => -lift2 (E.w.galoisConjugateBasis 1) c) hB
    have hProbEq : prob (fun o => E.w.galoisIntegerLift 1 (X k) o ≠ E.w.galoisIntegerLift 1 (blockPoints (matrixBlock k)) o + E.w.galoisIntegerLift 1 (E.shiftByLift matrixBlock X blockPoints k) o) =
        prob (fun o => E.w.galoisIntegerLift 1 (E.w.shiftByIntegralVector 1 (X k) ((fun c => -lift2 (E.w.galoisConjugateBasis 1) c) ∘ blockPoints (matrixBlock k))) o ≠
          E.w.galoisIntegerLift 1 (X k) o + (fun c => -lift2 (E.w.galoisConjugateBasis 1) c) (blockPoints (matrixBlock k) o)) := by
      refine Locality.prob_congr fun o => ?_
      change _ ≠ _ ↔ E.w.galoisIntegerLift 1 (E.shiftByLift matrixBlock X blockPoints k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have hqPos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hCardRatio : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ hqPos]; linarith
    have hBound := hProbEq ▸ hpr.trans hCardRatio
    refine ⟨?_, hBound, fun r => ?_⟩
    · intro ω ω' h
      have h1 : blockPoints (matrixBlock k) ω = blockPoints (matrixBlock k) ω' := congrArg Prod.fst h
      have h2 : E.shiftByLift matrixBlock X blockPoints k ω = E.shiftByLift matrixBlock X blockPoints k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.shiftByLift matrixBlock X blockPoints k o - coordReduce (E.w.galoisConjugateBasis 1) q (-lift2 (E.w.galoisConjugateBasis 1) (blockPoints (matrixBlock k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono ?_) hBound
      intro o h h'
      apply h
      show coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (E.w.galoisIntegerLift 1 (X k) o) =
        coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (E.w.galoisIntegerLift 1 (blockPoints (matrixBlock k)) o) +
          coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (E.w.galoisIntegerLift 1 (E.shiftByLift matrixBlock X blockPoints k) o)
      rw [h', coordReduce_add]

end ZetaTheory.PairedSumDecoupling

end
