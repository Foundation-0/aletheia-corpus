/- Reading edition
Proves separation of base and tagged slots and agreement of combined weights when ω
matches τ and top equals tagged rows, then derives the tower point shear reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints scaledCoordWeight)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem base_slots_separated_by_points (hR : LayeredChainIndexLaws K dep τ) :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => base_proof K dep τ (β, false)) fun β => (Sum.inr (β, true) : LayeredIndex K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injective9 h), fun β β' => ?_⟩
  exact hR.hChainNe β β' _

omit [DecidableEq ι] in
private theorem shift_eq_of_slot_at_top (hR : LayeredChainIndexLaws K dep τ) (ω : ι → ℝ≥0) (β : SignedDigitExpansion dep)
    (h : ω (G.SignedDigitExpansion.slot β) = τ (G.SignedDigitExpansion.slot β)) (h' : top K τ (G.SignedDigitExpansion.slot β) = slotExponent K τ (G.SignedDigitExpansion.slot β)) :
    (fun j => (prodA K dep τ + rightLayerWeights K dep τ ω) (base_proof K dep τ (β, false), j)) =
      fun j => (prodA K dep τ + rightLayerWeights K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : rightLayerWeights K dep τ ω (base_proof K dep τ (β, false), j) = 0 := (hR.weightSpec3 ω).1 (β, false) j
  change prodA K dep τ (base_proof K dep τ (β, false), j) + rightLayerWeights K dep τ ω (base_proof K dep τ (β, false), j) =
    0 + exceptionRateNNReal K dep τ ω ((β, true), j)
  rw [h₁, hR.hBaseEq7 β j]
  simp [exceptionRateNNReal, h, h']

theorem tower_point_shear_reduction : shearDisplacementBoundReduction := by
  intro initialInput firstConsequence hStageInput hStageReduction secondConsequence A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := initialInput K dep τ hK hS
  have L := firstConsequence K hK R.Z (K.indexedBlockRow (LayeredIndex K dep))
  have hStageSpec := (hStageInput K).1 (LayeredIndex K dep)
  have hloc := R.hCoordFamily.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hSixLeQPow : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  set top : SignedDigitExpansion dep → LayeredIndex K dep := fun β => base_proof K dep τ (β, false)
  set bot : SignedDigitExpansion dep → LayeredIndex K dep := fun β => Sum.inr (β, true)
  have hsep : SeparatedByPoints top bot := base_slots_separated_by_points hR
  have hTopBotBits : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have hBaseNetwork : K.WittRepresentable R.Z (K.indexedBlockRow _) (prodA K dep τ + rightLayerWeights K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.invLogPow 60 + K.invLogPow 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.extension9 (R.consistency ω) h2
  have hModifiedNetwork : K.WittRepresentable R.Z (addRowsWithCoefficients top bot (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow _)) (prodA K dep τ + rightLayerWeights K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.invLogPow 60 + K.invLogPow 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.shearMatrix top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 hBaseNetwork
  have hSeparatedCoords := (hStageSpec.shearMatrix top bot (fun β => z (G.SignedDigitExpansion.slot β)) hsep).2.2 hTopBotBits fun _ => 0
  have hPiComparison : IsAdapted (renameFamily2 g R.Z) (map_mem2 (embeddedDigitShear K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := firstConsequence K hK R.Z (addRowsWithCoefficients top bot (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow (LayeredIndex K dep)))
  have hCarry := L₀.carry R.Z (embeddedDigitShear K dep τ z) _ g _ _ _ 99 1 _ hloc hPiComparison hSeparatedCoords hModifiedNetwork
  have hTranslatedNetwork : K.WittRepresentable R.Z (K.indexedBlockRow _) (prodA K dep τ + rightLayerWeights K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.invLogPow 60 + K.invLogPow 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.shearMatrix top bot _ _ _ _ _ _ hsep fun β => ?_).1 hCarry
    by_cases h : z (G.SignedDigitExpansion.slot β) = 0
    · exact Or.inl (by simp [h, ValueContext.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (tailWeight · l) (shift_eq_of_slot_at_top hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have hGradedFamily : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K hK).2 R.Z (budget K dep τ) R.hCoordFamily hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := secondConsequence K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ hGradedFamily hTranslatedNetwork hBaseNetwork (by norm_num) (by norm_num) hSixLeQPow
  have one_le := hK.one_le_invLogPow (i := 60) (by norm_num)
  have hActionDistLe : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.invLogPow 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.towerSpan q m ω) (R.towerSpan q m ω) ≤ m * (7 * K.invLogPow 60) := by
    unfold boundedProductExpansion.towerSpan
    rw [← (A.placeData_actOn q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 IntegrableChain.o).1]
    refine ((A.bracket2 q).center_dist_le _ _).trans ?_
    rw [EquivariantModel.actOn_smul, ← EquivariantModel.smul_eq_actOn, MetricCone.dist_smul_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hActionDistLe (Nat.cast_nonneg m)
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMulLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.xs2.1])
  have hfin : K.L * (7 * K.invLogPow 60) ≤ K.invLogPow 10 * K.J := by
    have e₁ := hK.hundred_mul_invLogPow_le (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.errorBound_pos 73
    have e₃ := ValueContext.Admissible6.L_mul_invLogPow (K := K) 60
    have hScaleBound := hK.j_pos
    calc K.L * (7 * K.invLogPow 60) = 7 * (K.invLogPow 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.invLogPow 73 * K.J := by nlinarith
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right e₁ hScaleBound.le
  calc Real.log (q : ℕ) * dist (g • R.towerSpan q m ω) (R.towerSpan q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.invLogPow 60)) := mul_le_mul_of_nonneg_left hν hLogQNonneg
    _ = (m * Real.log (q : ℕ)) * (7 * K.invLogPow 60) := by ring
    _ ≤ K.L * (7 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMulLogLeL (by linarith)
    _ ≤ K.invLogPow 10 * K.J := hfin

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
