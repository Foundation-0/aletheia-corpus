/- Reading edition
Uses bounded polynomial equation descent to lift an irreducible polynomial to a subring
while preserving divisibility and irreducibility under every specialization to a field.
-/

import P.SpecialPoints.I.IntegralGenerationOverValuationRings
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.M.GradedIntegrality
open MvPolynomial Set Function PureShimura2.DerivationTools
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open AlgebraicHeight Setup6
open Fintype (card)
variable {B b : ℕ} (o : ScaleAtLeast65536 B)
variable (O b) in
def IntegralLinearDescent : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, productCoeff b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem tensorPow_iterate_A_le (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : scale2^[i] (A j B) ≤ A (j + 1) B :=
  (iterate_le_A_one_of_large (hundred_le_lam o) h).trans (A_comp_eq_add.trans (by rw [add_comm])).le
theorem bounded_option_equiv_left_symm {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, productCoeff B (q.coeff i)) :
    productCoeff (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ alg_bound_mono ((p _).2 _) (standardProductBasis le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, zero_coeff2])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem bounded_derivative_coeff {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, productCoeff B (q.coeff i)) (i : ℕ) :
    productCoeff (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact permutation_expansion_mono (boundedPoly_mul n (p _) (subFamily_C (of_int_cast_abs_le (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (constantLift (j := 0) o (by omega))) (tensorPow_iterate_A_le o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact permutation_expansion_mono (p _) (standardProductBasis le_rfl)
theorem exists_bounded_linear_comb_polynomial (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, productCoeff (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := constantLift (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), permutation_expansion_mono (poly_bound_sum_monomials n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    monomial_coeff (of_int_cast_abs_le (h i) l) _⟩) (tensorPow_iterate_A_le o 0), by simp [aeval_monomial]⟩
theorem exists_universally_irreducible_lift [IsAlgClosed k] {μ : MvPolynomial κ k} (p : productCoeff B μ) (h : Irreducible μ) (al : ∀ c, flagWeightsSatisfy B c → c ∈ O)
    (l : A 8 B ≤ b) (row : IntegralLinearDescent O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have hTwoLeA : ∀ j, 2 ≤ A j B := fun j => constantLift o (by omega)
  have hOneLeB : 1 ≤ B := one_le_two.trans (hTwoLeA 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := exists_nullstellensatz_certificate T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((card_le_of_degree_le T fun d m => ((hT d).1 m).le.trans p.1).trans
      (Setup6.scale2 o (ad (j := 0) o le_rfl (constantLift o (by omega))) (standardProductBasis n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => productConstraint T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((card_le_of_degree_le U fun d => (hU d).1).trans (Setup6.scale2 o (ad o (segmentProfile (j := 0) o (hTwoLeA 0) p.1) (constantLift o (by omega))) (standardProductBasis n))))).trans l)
      (fun d => by
        have a : productCoeff (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          permutation_expansion_mono (poly_bound_sum_monomials (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (segmentProfile o t t))))
            fun _ _ => permutation_expansion_mono (boundedPoly_mul t' (poly_bound_X (constantLift o (by omega)) _) (poly_bound_X (constantLift o (by omega)) _) (hTwoLeA 3)) (tensorPow_iterate_A_le o 3)) (tensorPow_iterate_A_le o 4)
        have a' : productCoeff (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := subFamily_C (alg_bound_mono (bounded_mul6 (by
          simpa using of_int_cast_abs_le (K := k) (R := B) (c := -1) (by simpa using hOneLeB) hOneLeB) (p.2 _) (hTwoLeA 0))
          (up (tensorPow_iterate_A_le o 0)))
        rw [map_factorSystem, e, productConstraint]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [coeff_add2]; exact alg_bound_mono (bounded_add4 (a.2 m) (a'.2 m) (hTwoLeA 5)) ((up (tensorPow_iterate_A_le o 5)).trans l)⟩) c 1
      (by simpa only [map_factorSystem, e, map_one, mul_comm] using u)
    exact irreducible_map_of_certificate T h hT U e (fun d => al _ (bounded_inv (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((standardProductBasis n).trans l) ((constantLift o (by simp)).trans l)
      (fun _ => e ▸ permutation_expansion_mono p ((standardProductBasis le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end PureShimuraBounds2.M.GradedIntegrality
