/- Reading edition
Shows that duplicating a weight family multiplies its bound at zero by √2 and combines
slope and transfer estimates for representations.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4
import P.Arithmetic.W.WittCoordinateLawAssemblyPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)

namespace DisjointScaleTransfer

private theorem weight_bound_sum_self_zero {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    hRelation3 S (sumWeightVector a a) 0 = √2 * hRelation3 S a 0 := by
  unfold hRelation3 blockMinGramForm
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sumWeightVector, blockMinGram]
  ring

end DisjointScaleTransfer

theorem disjoint_scale_transfer_reduction : heightTransferConsequence := by
  intro hSlopeInput transfer hSlopeStep hBaseStep hFiltrationLaws A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c fibreInterpInt hy hc
  obtain ⟨yWitness, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, hWittLaw, hGlue, -, -, -, hWittComp, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  choose I hI using fibreInterpInt.1
  obtain ⟨V, I', hdisj, hV⟩ := hWittLaw (Finset.univ.biUnion I) z
  have hGlued : JointLawApproximation (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hGlue Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      fibreInterpInt (fun _ => le_rfl) (by simp [prob])
    simpa using h
  have hLocV : ∀ β, Loc (V β) := fun β => hGlued.1 (.inr β)
  obtain ⟨g, hoff⟩ := hWittComp Z V 0 fibreInterpInt.1 hLocV (by rw [hV.2]; exact fibreInterpInt.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have hPowLe : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)
    omega
  have hLaws := hFiltrationLaws K hK
  have hGY : K.HasScaledBounds c (g • y) := (hLaws.mv g y yWitness.1).2.2.1 c yWitness
  have ht := transfer K.S y (g • y) (hLaws.low c y yWitness hQ) (hLaws.low c (g • y) hGY hQ)
  refine ⟨g, V, hGlued, ⟨?_, ?_⟩, DisjointScaleTransfer.weight_bound_sum_self_zero K.S a⟩
  · have h := hLaws.box c c y (g • y) yWitness hGY (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (hSlopeInput K.S).mono ((hSlopeInput K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.exceptionalPrimeBound_le_mu, hK.mu_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.IsFrameApproximationAtPrime P V w a (g • y) e (i * K.π) := by
        simpa using (hSlopeStep K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 fibreInterpInt.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := hBaseStep K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.translateWitt hP fibreInterpInt.1 hLocV hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.threshold_le_one])⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
