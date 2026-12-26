/- Reading edition
Constructs an intermediate base field preserving transcendence bases and admissible
valuations, and establishes numerical and vector space dimension estimates.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders
set_option autoImplicit false

namespace UniformPoints2.IntermediateFieldBounds.C
open IntermediateField Set UniformBounds2
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem valuation_condition_algebraic_iff {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Algebra.IsAlgebraic k F] (O : ValuationSubring K) : IsDiscreteValuationRingOver k O ↔ IsDiscreteValuationRingOver F O := by
  refine and_congr_right fun _ => ⟨fun h c => ?_, fun h c => IsScalarTower.algebraMap_apply k F K c ▸ h _⟩
  let _ : Algebra k O := ((algebraMap k K).codRestrict O h).toAlgebra
  have : IsScalarTower k O K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (((Algebra.IsIntegral.isIntegral (R := k) c).map (IsScalarTower.toAlgHom k F K)).tower_top (A := O))
  exact (show (y : K) = algebraMap F K c from e) ▸ y.2
theorem exists_intermediate_field_preserving_bases [CharZero k] (Q : Type) [Field Q] [Algebra Q k] (hFgQk : FinitelyGeneratedExtension Q k) (fg : FinitelyGeneratedExtension k K) (fl : (algebraicClosure k K).FG) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra k F) (_ : Algebra F K) (_ : IsScalarTower k F K) (_ : Algebra Q F), FinitelyGeneratedExtension Q F ∧ FinitelyGeneratedExtension F K ∧ FinitenessOverClosure F K ∧
      (∀ (σ : Type) (y : σ → K), IsTranscendenceBasis k y ↔ IsTranscendenceBasis F y) ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRingOver k O ↔ IsDiscreteValuationRingOver F O := by
  let a : Algebra Q (algebraicClosure k K) := ((algebraMap k _).comp (algebraMap Q k)).toAlgebra
  have : IsScalarTower Q k (algebraicClosure k K) := .of_algebraMap_eq' rfl
  have := fg_top_iff.1 hFgQk
  have := fg_top_iff.1 fg
  have := essFiniteType_iff.2 fl
  exact ⟨algebraicClosure k K, inferInstance, charZero_of_injective_algebraMap (algebraMap k _).injective, inferInstance, inferInstance, inferInstance, a,
    fg_top_iff.2 (.comp Q k _), fg_top_iff.2 (.of_comp k _ K), fun x h => ⟨⟨x, mem_algebraicClosure_iff.2 (h.restrictScalars k)⟩, rfl⟩,
    fun _ _ => Algebra.IsAlgebraic.isTranscendenceBasis_iff k _, valuation_condition_algebraic_iff⟩
theorem factorial_pow_prod_le_two_pow (n : ℕ) : 2 * 2 ^ n * (3 * n * (2 * (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n))) ≤ 2 ^ (2 * (n + 2) ^ 2) := by
  have a : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have b : n.factorial ≤ (2 ^ n) ^ n := n.factorial_le_pow.trans (Nat.pow_le_pow_left a n)
  have c : 2 * 2 ^ n * 3 + 1 ≤ 2 ^ 3 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  calc _ ≤ 2 * 2 ^ n * (2 ^ 2 * 2 ^ n * (2 * ((2 ^ n) ^ n * (2 * (2 ^ 2) ^ n) * (2 ^ 3 * 2 ^ n) ^ n))) := by gcongr <;> norm_num
    _ = 2 ^ (1 + n + (2 + n + (1 + (n * n + (1 + 2 * n) + (3 + n) * n)))) := by simp only [pow_add, pow_mul, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith)
theorem eq_zero_of_zsmul_eq_zero {U : Submodule k K} (f : U.FG) (g : RatiosGenerate k (U : Set K)) (t : ¬ Algebra.IsAlgebraic k K) : 1 < Module.finrank k U := by
  have := Module.Finite.iff_fg.2 f
  refine lt_of_not_ge fun h => t ⟨fun x => ?_⟩
  obtain ⟨v, hvSpan⟩ := finrank_le_one_iff.1 h
  refine mem_algebraicClosure_iff.1 ((g.ge.trans (adjoin_le_iff.2 ?_)) trivial)
  rintro _ ⟨a, u, b, w, rfl⟩
  obtain ⟨c, e⟩ := hvSpan ⟨a, u⟩
  obtain ⟨d, e'⟩ := hvSpan ⟨b, w⟩
  obtain rfl : c • (v : K) = a := congrArg Subtype.val e
  obtain rfl : d • (v : K) = b := congrArg Subtype.val e'
  rcases eq_or_ne (v : K) 0 with z | z
  · rw [z, smul_zero, zero_div]
    exact zero_mem (algebraicClosure k K)
  · rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_right _ _ z, ← map_div₀]
    exact (algebraicClosure k K).algebraMap_mem _
end UniformPoints2.IntermediateFieldBounds.C
