/- Reading edition
Combines a large-order frame height estimate with the Legendre j-height inequality and
explicit isogeny height bound to control cyclic subgroup orders under a bounded-degree
height hypothesis.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants
import P.AdditionalResults.B.BoundedDegreeHeightReductions
import P.AdditionalResults.L.LegendreHeightAndOrderDichotomy
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.T.TwoTorsionFrameExistence
import P.AdditionalResults.L.LocalSubgroupAndRadicalEstimates
import P.AdditionalResults.D.DiscriminantPrimeAndLogEstimates
import P.AdditionalResults.A.AdicRamificationAndRadicalMonotonicity
import P.AdditionalResults.R.RadicalFormulaAndWittHenselDescent
import P.AdditionalResults.L.LegendreJInvariantHeightBound
import P.AdditionalResults.F.FromSpecializationToIsogenyOrder
import P.AdditionalResults.E.ExplicitIsogenyHeightEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.IsShiftInvariant.BoundedDegreeOrderAssembly

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G NumberField IsDedekindDomain

def LargeOrderFrameHeightBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], BoundedDegreeHeightInequality (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
      AdmissibleSetup W N T → isogenyBoundFactor A B (Module.finrank ℚ K) ^ k1_2 < N → ∀ fr : Frame W,
        fr.H ≤ (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) * (Core.towerBound4 (isogenyBoundFactor A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem large_order_frame_height_bound (hTwoTorsion3 : TwoTorsionFieldDegreeBound) (hFieldTransfer2 : G.WeightedRadicalMonotonicity) (hLogRadical2 : G.NormalizedLogRadicalFormula) (hInput28 : LambdaRadicalBound) (hDiscrTrichotomy : LambdaDiscriminantTrichotomy) :
    LargeOrderFrameHeightBound := by
  intro A B hA K _ _ hU W _ N T hCompat47 hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := auxiliary_bound_ge_1024 hA B hd
  have hNPos : 0 < N := hCompat47.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have hK0 : fr.lambdaInSplittingField ≠ 0 := fun h => LegendreHeightReduction.lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lambdaInSplittingField ≠ 1 := fun h => LegendreHeightReduction.lambda_ne_one fr (congrArg Subtype.val h)
  let lambdaInAdjoin : ratAdjoin fr.lambdaInSplittingField := ⟨fr.lambdaInSplittingField, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hLambdaNeZero : lambdaInAdjoin ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hLambdaNeOne : lambdaInAdjoin ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hAdjoinDegreeLe : Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) ≤ Module.finrank ℚ (PrimeFieldClosure2 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (ratAdjoin fr.lambdaInSplittingField).val.toLinearMap) Subtype.val_injective
  have hd' := hTwoTorsion3 K W
  have hUApplied := hU (ratAdjoin fr.lambdaInSplittingField) (hAdjoinDegreeLe.trans hd') lambdaInAdjoin hLambdaNeZero hLambdaNeOne
  clear hU
  generalize hkDef2 : isogenyBoundFactor A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hCore := LegendreHeightReduction.one_le_log_six_mul hNPos
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight2 fr.lam + 1 := rfl
  have hh := HeightElimination2.affineHeight_nonneg fr.lam
  have hHeightEq : affineHeight2 lambdaInAdjoin = affineHeight2 fr.lam := by
    have a := affine_height_embedding_invariance (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) lambdaInAdjoin
    have b := affine_height_embedding_invariance (PrimeFieldClosure2 W) (AlgebraicClosure K) (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) fr.lambdaInSplittingField
    have a' : affineHeight2 fr.lambdaInSplittingField = affineHeight2 lambdaInAdjoin := a
    have b' : affineHeight2 fr.lam = affineHeight2 fr.lambdaInSplittingField := b
    exact (b'.trans a').symm
  rw [hHeightEq] at hUApplied
  have hOneLeAdjoinDegree : 1 ≤ Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) := Module.finrank_pos
  have hfr := hFieldTransfer2 (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (ratAdjoin fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) lambdaInAdjoin hLambdaNeZero hLambdaNeOne
  have hr0 := (hLogRadical2 (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin hLambdaNeZero hLambdaNeOne).1
  have hR := (hLogRadical2 (PrimeFieldClosure2 W) fr.lambdaInSplittingField hK0 hK1).1
  have hLambdaRadBound := hInput28 K W N T hCompat47 fr
  have hDiscrCases := hDiscrTrichotomy K W N T hCompat47 fr k hk
  rw [hH] at hLambdaRadBound hDiscrCases ⊢
  have hDegreeRadicalLe : (Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) : ℝ) * normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin ≤
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := hfr
  generalize Module.finrank ℚ (ratAdjoin fr.lambdaInSplittingField) = n0 at *
  generalize Module.finrank ℚ (PrimeFieldClosure2 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have hOneLeBaseDegree : (1 : ℝ) ≤ n0 := by exact_mod_cast hOneLeAdjoinDegree
  have hBaseDegreeLe : (n0 : ℝ) ≤ d' := by exact_mod_cast hAdjoinDegreeLe
  have hDegreeLeSixMul : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases hDiscrCases with h | h | h
  · have : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.towerBound4 k : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) hCore
    nlinarith
  · exfalso
    have h1 := LegendreHeightReduction.core_threshold_le_order_cutoff k hk
    have h2 : (16 * Core.towerBound4 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.towerBound4 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have hScaleBound : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hBaseDegreeLe B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) hDegreeLeSixMul _
      have hScaledPowLeK : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← hkDef2]; exact Nat.le_ceil _
      have hD4Nonneg : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have hDegreeProductLePow : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 hD4Nonneg) (by linarith)
      have hPowLeSixDegreePow : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have hkNPowLe : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hkPowSixLeN : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold k1_2; norm_num)) hN)
        exact_mod_cast this
      have hkLeSixthRoot : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hkPowSixLeN (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 hkLeSixthRoot
    have hLogTwoNNonneg : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hLogLe : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hRadicalLeDegreeMul : normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin ≤ (d' : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := by nlinarith
    have key := LegendreHeightReduction.height_bound_of_radical_and_discr (A * (n0 : ℝ) ^ B) d' k (Core.towerBound4 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField) (normalizedLogRadical (ratAdjoin fr.lambdaInSplittingField) lambdaInAdjoin)
      (normalizedLogDiscriminant (ratAdjoin fr.lambdaInSplittingField)) (affineHeight2 fr.lam) (by positivity) (by linarith) hScaleBound hk' hM (by positivity) hkNPowLe hLogTwoNNonneg hLogLe
      hCore hh hR hRadicalLeDegreeMul hLambdaRadBound h hUApplied
    have : 0 ≤ affineHeight2 fr.lam + 1 := by linarith
    linarith

theorem order_or_j_height_of_frame_bound (hHyp7 : G.LegendreJHeightBound) (hFrameBound : LargeOrderFrameHeightBound) : BoundedDegreeOrderOrJHeight := by
  intro A B hA K _ _ hU W _ N hS
  by_cases hN : N ≤ isogenyBoundFactor A B (Module.finrank ℚ K) ^ k1_2
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := auxiliary_bound_ge_1024 hA B hd
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have hCompat47 : AdmissibleSetup W N T := ⟨hNPos, hT, hσ⟩
    obtain ⟨fr⟩ := frame_exists K W
    have h1 := hFrameBound A B hA K hU W N T hCompat47 hN fr
    have hj := LegendreHeightReduction.j_eq_legendre fr
    have h2 := affine_height_embedding_invariance K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := hHyp7 (AlgebraicClosure K) fr.lam (LegendreHeightReduction.lambda_ne_zero fr) (LegendreHeightReduction.lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact LegendreHeightReduction.j_height_bound_of_lambda_bound _ hk _ _ _ (LegendreHeightReduction.one_le_log_six_mul hNPos) h3 h1

theorem order_bound_of_order_or_j_height (h0 : BoundedDegreeOrderOrJHeight) : BoundedDegreeIsogenyOrderBound := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N hNPos2 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hThresholdLe : (1024 : ℝ) ≤ (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast auxiliary_bound_ge_1024 hA B hd
  have hdk := HeightElimination2.degree_le_auxiliary_bound hA B (Module.finrank ℚ K)
  have hIEApplied := hIE K W N hNPos2 hS
  have hMassNe2 := h0 A B hA K hU W N hS
  generalize k1_2 = e at hMassNe2 ⊢
  set k : ℝ := (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have hPowAddTwo : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [hPowAddTwo]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hMassNe2 with h1 | h2
  · have hNLePow : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have hPowLeMul : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have hPowProductLeScaled : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans hPowProductLeScaled
    have hOneLeScaled : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans hPowLeMul
    have hZ2 := Real.self_le_rpow_of_one_le hOneLeScaled (by linarith : (1 : ℝ) ≤ 2 * κ)
    have hOneLeSixCSq : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have hLogEq11 : 0 ≤ affineHeight2 W.j := HeightElimination2.affineHeight_nonneg _
    exact HeightElimination2.order_bound_of_log_height_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk hLogEq11 h2 hIEApplied

theorem explicit_order_bound_of_isogeny_bound (hA : BoundedDegreeIsogenyOrderBound) (hIE : ExplicitIsogenyHeightBound) : BoundedDegreeExplicitOrderBound := by
  intro A B hA1 K _ _ hU W _ N hNPos3 hs
  exact hA A B isogenyHeightConstant isogenyHeightExponent hA1 (by unfold isogenyHeightConstant; exact one_le_pow₀ (by norm_num)) (by unfold isogenyHeightExponent; norm_num) hIE
    K hU W N hNPos3 hs

end CyclicIsogenyBounds.IsShiftInvariant.BoundedDegreeOrderAssembly

namespace CyclicIsogenyBounds.IsShiftInvariant

theorem bounded_degree_order_or_j_height : CyclicIsogenyBounds.BoundedDegreeOrderOrJHeight :=
  BoundedDegreeOrderAssembly.order_or_j_height_of_frame_bound CyclicIsogenyBounds.G.legendre_j_height_bound
    (BoundedDegreeOrderAssembly.large_order_frame_height_bound CyclicIsogenyBounds.F.two_torsion_field_degree_bound CyclicIsogenyBounds.G.weighted_radical_monotonicity CyclicIsogenyBounds.G.normalized_log_radical_formula CyclicIsogenyBounds.F.lambda_radical_bound
      (CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.lambda_discriminant_trichotomy CyclicIsogenyBounds.F.discriminant_prime_and_log_bounds))

theorem bounded_degree_isogeny_order_bound : CyclicIsogenyBounds.BoundedDegreeIsogenyOrderBound := BoundedDegreeOrderAssembly.order_bound_of_order_or_j_height bounded_degree_order_or_j_height

theorem bounded_degree_explicit_order_bound : CyclicIsogenyBounds.BoundedDegreeExplicitOrderBound := BoundedDegreeOrderAssembly.explicit_order_bound_of_isogeny_bound bounded_degree_isogeny_order_bound CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.explicit_isogeny_height_bound

end CyclicIsogenyBounds.IsShiftInvariant
