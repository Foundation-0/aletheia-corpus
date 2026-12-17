/- Reading edition
Provides a primitive recursive size instance for an explicit power expression and derives
the unipotent product statement from the good reduction bound and exponential lifting
inputs.
-/

import P.PureShimura.U.UnipotentWordsInWeightFiltrations
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (Vec2 n K)) (H : Vec2 n K)
variable {c V H}
end
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (c g k : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (iteratedExponent c g k)) i := isLinearApproach_of_le (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [iteratedExponent, Function.iterate_succ_apply', ← iteratedExponent, stepExponent, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem unipotent_products_of_inputs [PureShimuraBounds2.T.Sc] (hG : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) (hE : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation := by
  intro c
  obtain ⟨gBound, hGBound⟩ := hG c
  obtain ⟨exponent, hCE⟩ := hE c
  refine ⟨max (1 + gBound + iteratedExponent c gBound c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b hB V h r hz hh hV hGroupInput h0 hr
  have hb := one_le_of_within_bounds L v hB
  have hz' := spectrum_bound_neg L hz
  have hAdNegPreservesV : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [PureShimura2.L.ad_neg, Matrix.neg_mulVec]; exact V.neg_mem (hV h hGroupInput x hx)
  have hNegHSpec := hGBound n L K v b hB (-h) hz' (vec_bound_neg v hh)
  obtain ⟨hGroupEstimate2, -, -⟩ := hCE n L K v b hB
  refine ⟨fun m hm hMAux => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, hsMem12, hSSpec⟩ := exists_word_translating_h L v hB hV hz' hAdNegPreservesV hNegHSpec h0 hr hm hMAux
    exact ⟨s.prod, ⟨s, hs1.le, rfl, word_bound_mono L v hsMem12
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, hSSpec⟩
  obtain ⟨s, hs1, rfl, hsMem12⟩ := hu
  have hSBound : IsLowerUnipotentWord L v V (-h) r s := hsMem12
  have hinv : IsLowerUnipotentWord L v V (-h) r (s.map (·⁻¹)).reverse := word_inv_reverse L v hSBound
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨word_prod_mem_unipotent L v hSBound, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => word_prod_sub_mem_lo_pred L v hz' hSBound hy, ?_⟩
  · refine matrix_bound_mono v (word_prod_sub_one_bound L v hz' hB h0 hr hSBound) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => word_prod_mem_sub L v hV hz' hSBound hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact word_prod_mem_sub L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : IsLowerUnipotentWord L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ generatedGroup L K :=
        (generatedGroup L K).mul_mem ((generatedGroup L K).inv_mem (word_prod_mem_unipotent L v hSBound)) (word_prod_mem_unipotent L v hs'')
      have hm : PureShimura2.L.harm L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (hGroupEstimate2 hmem).1).1
      refine eq_one_of_unipotent_fix L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := word_prod_sub_mem_lo_pred L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact word_prod_sub_mem_lo_pred L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact word_prod_sub_mem_lo_pred L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (lo_mono L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end PureShimura2.PadicLevelBounds
