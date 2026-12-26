/- Reading edition
Combines a left-base supplement, coordinate weights and a derivation basis into a
downstream statement about derivations on discrete valuation rings.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.D.DiscreteValuationDerivations
set_option autoImplicit false

namespace UniformPoints2.DiscreteValuationDerivation
open Set

theorem dvr_derivation_statement_of_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformPoints2.jacobianMinorGivesChart := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i hUnit tb mem v1 hAdaptedBasis hu
  obtain ⟨D, hDCompat, -⟩ := (hDualDerivations k K fg σ _ tb).1
  obtain ⟨⟨coordWeight, hValAlgIff⟩, -, -, hUpdateMem, -⟩ := hAdaptedBasisProps k K fg σ O u i hAdaptedBasis
  obtain ⟨π, un, fac⟩ := exists_uniformizer_factorization O
  have d' := hUpdateMem π un
  obtain ⟨E, hECompat, -⟩ := (hDualDerivations k K fg σ _ d'.1).1
  have hDerivPreserves : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine shiftDerivation k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have hEPi : E i π = 1 := by simpa using hECompat.dual i i
  have hEOther : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using hECompat.dual i j
  have hAdjoinMem : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact hValAlgIff c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, hDCompat, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := mul_derivation_mem_adjoin (D a) hUnit.1 (by
    rintro _ ⟨b, rfl⟩
    have := hDCompat.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) hUnit.2
  have hDeltaDMem : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => hAdjoinMem _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := hDerivPreserves _ (derivation_uniformizer_mem un.1 un.2.1 fac hAdjoinMem (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, hDerivPreserves _ (hEPi ▸ one_mem O) (fun j n => hEOther j n ▸ zero_mem O) y my, hDerivPreserves (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [hEPi, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [hEOther j n, mul_zero, sub_zero]
      exact hDeltaDMem j n) y my⟩) hDeltaDMem x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end UniformPoints2.DiscreteValuationDerivation
