/- Reading edition
Uses coordinate size and ideal estimates to transfer valuation domination to algebraic
specializations with uniform bounds at infinite places, finite valuations, and affine
heights.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.L.LocalBoundsFromPolynomialRelations
import P.AdditionalResults.B.BoundedAlgebraicRelationElimination
import P.AdditionalResults.B.BoundedValuationRelations
import P.AdditionalResults.T.ThreeModuleDependencyBundle
set_option autoImplicit false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Fintype (card)
noncomputable section
namespace ImportedFramework.K

theorem specialization_bounds_of_size_bounds (ids : coordinateSizeAndIdealBounds) : valuationSpecializationBounds := by
  intro K σ κ _ _ _ _ g hc a b hs hb
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := PolynomialRelationLocalBounds.exists_transcendence_basis_subfamily3 (k := Qbar) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 (U c g)) (U c g) := fun c _ => .pairSub (SupplementaryConsequences.self_le_T 0 _)
  have hUZero := le_U 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := le_uniform_of_tower_le 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := uniform_mono
  have hUBound : g + 65536 ≤ U 41 g := add_le_U_succ 40 g
  have hTLe := SupplementaryConsequences.self_le_T 20 (U 41 g)
  have sz : ∀ l, BoundedAlgebraicPresentation y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (le_U 1 g)) sub l (BoundConditions.mem_relative_closure_iff_algebraic.2 (al l))
    rwa [U_add] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, Bounded2 (SupplementaryConsequences.T 20 (SupplementaryConsequences.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    SupplementaryConsequences.B.valuationIntegralRelation_holds K τ κ (SupplementaryConsequences.T 20 (U 41 g)) y (fun l => b l / a i) ⟨PolynomialRelationLocalBounds.algebraicIndependent_rat ind, by omega, fun l =>
      ((BoundConditions.curve_valuation_ratio_cases K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), PolynomialRelationLocalBounds.bounded_X7 (by omega) _,
        PolynomialRelationLocalBounds.bounded_X7 (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => PolynomialRelationLocalBounds.exists_valuation_ratio_ge_one O (hb O (PolynomialRelationLocalBounds.algebraMap_mem_of_isAlgebraic (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have hTT : SupplementaryConsequences.T 20 (SupplementaryConsequences.T 20 (U 41 g)) ≤ U 43 g := tower_le_U_succ (c := 42) (tower_le_U_succ (c := 41) le_rfl)
  have hFactLe : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := le_uniform_of_tower_le 43 5 (.mul .discriminant_estimates_le_bound (.factorial3 (.pow (j := 0) .discriminant_estimates_le_bound (x 43))))
  have hUMonoNinety : U 44 g ≤ U 90 g := uniform_mono
  have hUMonoNinetyOne : U 44 g ≤ U 91 g := uniform_mono
  have hFactPos := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, hFactPos, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := PolynomialRelationLocalBounds.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := PolynomialRelationLocalBounds.spec (k := Qbar) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, hR⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos hTT), q R r2, hR⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := absolute_height_le_of_local_bounds (b := β) ha hasAdjustedPlaceBound_one 0 0 _ hFactPos (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m hFactLe
  have l1 := Real.log_natCast_nonneg N
  have hLogLe := Real.log_le_self (Nat.cast_nonneg N)
  have hNLe : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast hFactLe.trans hUMonoNinetyOne
  have hm := normalized_log_height_nonneg3 β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end ImportedFramework.K
