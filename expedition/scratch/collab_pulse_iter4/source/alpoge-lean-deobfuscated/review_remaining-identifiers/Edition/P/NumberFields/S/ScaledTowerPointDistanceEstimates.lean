/- Reading edition
Bounds distances and renaming displacements after scaling by m and applying ν, then
combines these bounds with earlier reductions to obtain tower point estimates.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ForwardChainAndDisplacementOfGrowth

variable {A : LocalExpansionData} {q : Nat.Primes}

theorem dist_nu_nat_smul_le2 (m : ℕ) (y y' : A.M.F) :
    dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans ?_
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_centerByFirstMoment_le (A.bracket2 q).mass_eq_one y y') (Nat.cast_nonneg m)

theorem dist_smul_nu_self_le (g : finiteRenamingGroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.bracket2 q).centeredLift ((m : ℝ≥0) • y) = (A.bracket2 q).centeredLift ((m : ℝ≥0) • (g • y)) :=
    (A.placeData_actOn q g ((m : ℝ≥0) • y) y ((A.bracket2 q).centeredLift y)).1.symm.trans
      (congrArg (A.bracket2 q).centeredLift (A.toEquivariantModel.actOn_smul g (m : ℝ≥0) y))
  rw [h]
  exact dist_nu_nat_smul_le2 m (g • y) y

end ForwardChainAndDisplacementOfGrowth

open ForwardChainAndDisplacementOfGrowth in
theorem chain_contraction_conclusion : contractionConsequence := by
  intro initialInput hInitialConsequence firstConsequence hStageReduction secondConsequence extraInput initialExtraConsequence A n ι _ _ K dep τ hK hS R q m hG
  have initialData := initialInput K dep τ hK hS
  have hInitialResult := hInitialConsequence K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hBudgetLower : ∀ α, K.hXAux ≤ budget K dep α := fun α => (initialData.size α).2
  have hStageTenPi : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K hK).2 R.Z (budget K dep) R.hCoordFamily initialData.card.1).1 hBudgetLower 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hOneLeInvLogPow : 1 ≤ K.invLogPow 60 := hK.one_le_invLogPow le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := initialExtraConsequence K dep τ hK hS q R.Z ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.invLogPow 59) hloc (div_nonneg hK.piBound2.1.le (hK.prime_pow_real_pos 20).le)
      (mul_nonneg hm (hK.errorBound_pos 59).le) hG.step
    have hB := (extraInput R.Z ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.point2 q m) hL
    have h5 := secondConsequence K hK R.Z (K.indexedBlockRow _) (prodA K dep τ) (action2 K dep τ) R.y₀ R.yp (K.invLogPow 60) (K.invLogPow 60)
      100 100 1 1 hStageTenPi R.extension9 R.hYp.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, hInitialResult.top_and_neg_decomposition]
    have hd : dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • R.yp)) (R.point2 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) :=
      (dist_nu_nat_smul_le2 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.invLogPow 59) = m * K.invLogPow 44 := by
      rw [mul_left_comm, hK.Q_pow_mul_invLogPow (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hHundredLeQSq : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_mul_pow_le_pow (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.invLogPow 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.invLogPow 60 + K.invLogPow 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hInvLogPowLeLam3 : K.invLogPow 44 ≤ K.lam :=
        (hK.errorBound_antitone (i := 0) (j := 44) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
      have hInvLogPowLeLam2 : K.invLogPow 60 ≤ K.lam :=
        (hK.errorBound_antitone (i := 0) (j := 60) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hHundredLeQSq hK.eventually_lam_pos.le
      linarith [hK.eventually_one_le_lam]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.Q_pow_mul_div_pow K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_mul_pow_le_pow (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.piBound2.1.le (by norm_num) (by linarith)
    refine (extraInput R.Z (R.point2 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hScaledUnitBound := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hScaledUnitBound]
  ·
    intro g hoff
    have hLeftBudgetZero : JointLawApproximation (R.Z ∘ Prod.map Sum.inl id) (K.flipFirstBlock (budget K dep ∘ Sum.inl)) 0 :=
      ArithmeticCore.E.witt_coordinate_laws.1 R.Z _ 0 R.hCoordFamily
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hLeftStageTenPi : K.S.StructuralData (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((hStageReduction K hK).2 _ (budget K dep ∘ Sum.inl) hLeftBudgetZero initialData.card.2.1).1 (fun α => hBudgetLower _) 10
        (by norm_num)
    have hIdCompatibility : IsRowFormPullback id (K.indexedBlockRow (DigitLayerIndex K dep)) (K.indexedBlockRow (DigitLayerIndex K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hLeftMapRelation : IsAdapted (renameFamily2 g (R.Z ∘ Prod.map Sum.inl id)) (map_mem2 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (firstConsequence K hK (R.Z ∘ Prod.map Sum.inl id) (K.indexedBlockRow (DigitLayerIndex K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.indexedBlockRow (DigitLayerIndex K dep)) g (activeLayerWeight K dep τ) R.y₀ (K.invLogPow 60) 99 1 1
      (fun α => hloc _) hLeftMapRelation hIdCompatibility R.hBase45
    have h3 := secondConsequence K hK (R.Z ∘ Prod.map Sum.inl id) (K.indexedBlockRow (DigitLayerIndex K dep)) (activeLayerWeight K dep τ) (activeLayerWeight K dep τ)
      (g • R.y₀) R.y₀ (K.invLogPow 60) (K.invLogPow 60) 99 100 1 1 hLeftStageTenPi h2 R.hBase45 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.invLogPow 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_smul_nu_self_le g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := secondConsequence K hK R.Z (K.indexedBlockRow _) (prodA K dep τ) (prodA K dep τ) R.y₀ R.y₀ (K.invLogPow 60) (K.invLogPow 60)
      100 100 1 1 hStageTenPi R.extension9 R.extension9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm2 R.y₀.centerByFirstMoment := by
      have h := dist_nonneg (x := (A.bracket2 q).centeredLift R.y₀) (y := IntegrableChain.o)
      rwa [FiltrationPlace.dist_centeredLift_origin] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.xs2.1]
    unfold LogWeightedDistanceBound boundedProductExpansion.point2
    rw [FiltrationPlace.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm2 R.y₀.centerByFirstMoment) = (m * Real.log (q : ℕ)) * norm2 R.y₀.centerByFirstMoment := by ring
      _ ≤ K.L * norm2 R.y₀.centerByFirstMoment := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (hRelation3 K.S (prodA K dep τ) 0 + K.invLogPow 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * hRelation3 K.S (prodA K dep τ) 0 + K.invLogPow 73 * K.J := by rw [mul_add, ValueContext.Admissible6.L_mul_invLogPow]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hInvLogPowLeLam : K.invLogPow 73 ≤ K.lam :=
            (hK.errorBound_antitone (i := 0) (j := 73) (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
          have hQPowLower := hK.hundred_mul_pow_le_pow (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at hQPowLower
          have hInvLogPowMulJBound : K.invLogPow 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.eventually_lam_pos]) hK.j_pos.le
          linarith [hInitialResult.all]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
