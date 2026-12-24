/- Reading edition
Bounds valuations of determinants via column and subspace bounds, finds
valuation-realizing integer combinations, and compares counts of bounded-degree monomials
when degrees double.
-/

import P.AdditionalResults.G.GenericPointsAndFormMonomials
import P.AdditionalResults.V.ValuationDeterminantAndProductBases
import P.AdditionalResults.H.HomogeneousSpanByFormMonomials
import P.AdditionalResults.S.SubfieldDeterminantLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open MvPolynomial Module BoundContext SupplementaryConditions
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem valuation_det_le_prod_column_bounds3 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := SupplementaryConditions.ValuationDeterminants.valuation_det_le_prod_column_bounds3 O A n h
theorem valuation_det_le_pow_finrank (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S :=
  SupplementaryConditions.ValuationDeterminants.valuation_det_le_pow_finrank O A hA S t h
theorem valuation_det_mul_det_le_pow_mul_prod (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := SupplementaryConditions.ValuationDeterminants.valuation_det_mul_det_le_pow_mul_prod O A hA C B t n h hB
theorem char_pow_card_eq_det [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := SupplementaryConditions.ValuationDeterminants.char_pow_card_eq_det χ M h
theorem exists_nat_linear_combination_max_valuation [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = maxValuation2 O (y i) := SupplementaryConditions.ValuationDeterminants.exists_nat_linear_combination_max_valuation O hO y

variable {N : ℕ}
theorem eval_matrix_det_ne_zero {n m : ℕ} (g : Fin n → ProjPolynomial L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → CoordSpace L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, isGenericOverSubfield (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 :=
  GenericEvaluationAux.eval_matrix_det_ne_zero g hg hm E z hc hz h
theorem two_mul_card_monomials (k : ℕ) : Fintype.card (BoundedMultiIndex N k) = (k + N).choose N :=
  GenericEvaluationAux.two_mul_card_monomials k
theorem card_monomials_mono {k k' : ℕ} (h : k ≤ k') : Fintype.card (BoundedMultiIndex N k) ≤ Fintype.card (BoundedMultiIndex N k') :=
  GenericEvaluationAux.card_monomials_mono h
theorem card_monomials_double_le (n b : ℕ) : Fintype.card (BoundedMultiIndex N (8 * n + b)) ≤ 2 ^ N * Fintype.card (BoundedMultiIndex N (4 * n + b)) :=
  GenericEvaluationAux.card_monomials_double_le n b
theorem card_monomials_ratio_le (hN : 1 ≤ N) {n b : ℕ} (hb : b + 2 ≤ n) :
    4 * Fintype.card (BoundedMultiIndex N (2 * n + b)) ≤ 3 * Fintype.card (BoundedMultiIndex N (4 * n + b)) :=
  GenericEvaluationAux.card_monomials_ratio_le hN hb
theorem exists_monomial_basis (k : ℕ) : ∃ μ : Basis (BoundedMultiIndex N k) L (homogeneousSubmodule (Fin (N + 1)) L k),
    ∀ α, (μ α : ProjPolynomial L N) = X 0 ^ (k - α.1.degree) * ∏ i : Fin N, X i.succ ^ α.1 i :=
  GenericEvaluationAux.exists_monomial_basis k
theorem exists_product_basis {s b₀ : ℕ} (Φ : Fin (N + 1) → ProjPolynomial L N) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin (N + 1) → Fin (N + 1) → ProjPolynomial L N) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ)
    (hk : k = a * s + (N + 1) * b₀) :
    ∃ g : Basis (BoundedMultiIndex N k) L (homogeneousSubmodule (Fin (N + 1)) L k), ∀ α, isFormMonomial Φ a ((N + 1) * b₀) (g α) :=
  GenericEvaluationAux.exists_product_basis Φ hΦ A h a k hk

end
end SupportingContext.HeightAndValuationLemmas
