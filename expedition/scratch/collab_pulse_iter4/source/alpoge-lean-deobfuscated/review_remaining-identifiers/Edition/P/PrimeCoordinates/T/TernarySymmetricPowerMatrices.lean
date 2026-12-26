/- Reading edition
Defines ternary linear forms, their products and the coefficient matrix of homogeneous
polynomials of degree n. It proves the symmetric power matrix is multiplicative in reverse
order, sends the identity to the identity and counts multi-indices.
-/

module
public import P.PrimeCoordinates.I.IntegerStepMomentSummations
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ}

abbrev TernaryPolynomial (K : Type) [Field K] : Type := MvPolynomial (Fin 3) K
def ratio_scalar_descends (l : Fin 3 → K) : TernaryPolynomial K := ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i
def rowFormProduct (g : Matrix (Fin 3) (Fin 3) K) (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, ratio_scalar_descends (g r) ^ m r
def ternaryMonomial (K : Type) [Field K] (m : Fin 3 → ℕ) : TernaryPolynomial K := ∏ r, MvPolynomial.X r ^ m r
def coefficientMatrix {ι : Type} (f : ι → TernaryPolynomial K) (n : ℕ) : Matrix (WittMultiIndex n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)

theorem symPow_eq_coefficientMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : homogeneousSubstitutionMatrix g n = coefficientMatrix (fun m : WittMultiIndex n => rowFormProduct g m.1) n := rfl

theorem sum_exponents_eq (m : WittMultiIndex n) : m.1 0 + m.1 1 + m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1

theorem prod_X_pow_eq_monomial2 (m : Fin 3 → ℕ) : ternaryMonomial K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  simp [ternaryMonomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype]

theorem linearForm_homogeneous (l : Fin 3 → K) : (ratio_scalar_descends l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X (l i) i

theorem linearForm_pow_homogeneous (l : Fin 3 → K) (j : ℕ) : (ratio_scalar_descends l ^ j).IsHomogeneous j := by simpa using (linearForm_homogeneous l).pow j

theorem rowFormProduct_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : WittMultiIndex n) : (rowFormProduct g m.1).IsHomogeneous n := by
  simpa [rowFormProduct, Fin.sum_univ_three, sum_exponents_eq m] using
    MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun r => m.1 r) fun r _ => linearForm_pow_homogeneous (g r) (m.1 r)

private def toWittMultiIndex2 (d : Fin 3 →₀ ℕ) (hd : d.degree = n) : WittMultiIndex n :=
  ⟨fun i => d i, Finset.mem_piAntidiag.2 ⟨by rw [← hd, Finsupp.degree_eq_sum], fun _ _ => Finset.mem_univ _⟩⟩

theorem homogeneous_expansion {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    F = ∑ m : WittMultiIndex n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • ternaryMonomial K m.1 := by
  ext d
  simp only [prod_X_pow_eq_monomial2, MvPolynomial.smul_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = n
  · rw [Fintype.sum_eq_single (toWittMultiIndex2 d hd) fun m hm =>
      ite_eq_right fun h => hm (Subtype.ext (funext fun i => by simp [toWittMultiIndex2, ← h]))]
    simp [toWittMultiIndex2]
  · rw [hF.coeff_eq_zero hd, eq_comm]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right ?_
    rintro rfl
    exact hd (by simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.1 m.2).1)

theorem sum_linearMap_monomial_coeff (T : TernaryPolynomial K →ₗ[K] K) {F : TernaryPolynomial K} (hF : F.IsHomogeneous n) :
    ∑ m : WittMultiIndex n, T (ternaryMonomial K m.1) * F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [homogeneous_expansion hF]
  simp [map_sum, mul_comm]

theorem aeval_prod_X_pow {A : Type} [CommRing A] [Algebra K A] (f : Fin 3 → A) (m : Fin 3 → ℕ) :
    MvPolynomial.aeval f (ternaryMonomial K m) = ∏ r, f r ^ m r := by simp [ternaryMonomial, map_prod, _root_.map_pow]

theorem aeval_linearForm_eq_vecMul (γ : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    MvPolynomial.aeval (fun r => ratio_scalar_descends (γ r)) (ratio_scalar_descends l) = ratio_scalar_descends (Matrix.vecMul l γ) := by
  simp [ratio_scalar_descends, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem aeval_rowFormProduct (g γ : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) :
    MvPolynomial.aeval (fun r => ratio_scalar_descends (γ r)) (rowFormProduct g a) = rowFormProduct (g * γ) a := by
  simp only [rowFormProduct, map_prod, _root_.map_pow, aeval_linearForm_eq_vecMul]; rfl

theorem symPow_mul_rev (g γ : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : homogeneousSubstitutionMatrix (g * γ) n = homogeneousSubstitutionMatrix γ n * homogeneousSubstitutionMatrix g n := by
  ext m m'
  rw [Matrix.mul_apply, symPow_eq_coefficientMatrix, coefficientMatrix, ← aeval_rowFormProduct, homogeneous_expansion (rowFormProduct_homogeneous g m'),
    map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, aeval_prod_X_pow, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
  rfl

theorem symPow_one (n : ℕ) : homogeneousSubstitutionMatrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  rw [symPow_eq_coefficientMatrix, coefficientMatrix, show rowFormProduct 1 m'.1 = ternaryMonomial K m'.1 by simp [rowFormProduct, ternaryMonomial, ratio_scalar_descends, Matrix.one_apply],
    prod_X_pow_eq_monomial2, MvPolynomial.coeff_monomial, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, eq_comm]

theorem symPow_comap_bot_of_det_ne_zero {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (n : ℕ) :
    comap2 (homogeneousSubstitutionMatrix g n) (⊥ : M.Sub (WittMultiIndex n)) = ⊥ := by
  refine le_antisymm (fun y hy => ?_) bot_le
  have h : act2 M.W (homogeneousSubstitutionMatrix g⁻¹ n) (act2 M.W (homogeneousSubstitutionMatrix g n) y) = y := by
    rw [arithmeticAction_comp_apply, ← symPow_mul_rev, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), symPow_one, arithmeticAction_one]; rfl
  simpa [show act2 M.W (homogeneousSubstitutionMatrix g n) y = 0 from hy] using h.symm

theorem sum_first_exponent (f : ℕ → ℝ) (n : ℕ) :
    ∑ m : WittMultiIndex n, f (m.1 0) = ∑ d ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (d + 1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0 + m.1 1, m.1 0⟩)
    (fun x hx => ⟨![x.2, x.1 - x.2, n - x.1], Finset.mem_piAntidiag.2 ⟨?_, fun _ _ => Finset.mem_univ _⟩⟩)
    (fun m _ => ?_) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_) (fun x hx => ?_) fun _ _ => rfl
  · simp [Fin.sum_univ_three] at hx ⊢
    omega
  · have := sum_exponents_eq m
    simp
    omega
  · have := sum_exponents_eq m
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp <;> omega
  · simp at hx ⊢
    congr 1
    omega

theorem card_multiIndex_eq_choose (n : ℕ) : (Fintype.card (WittMultiIndex n) : ℝ) = ((n + 2).choose 2 : ℕ) := by
  simpa [← Nat.sum_range_add_choose] using sum_first_exponent (fun _ => (1 : ℝ)) n

theorem codim_symPow_integer_steps {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R)
    (hn : 2 * R ≤ n + 1) :
    size2 (⊤ : M.Sub (WittMultiIndex n)) - size2 (transformedStepSubmodule g z R n) = (n + 1) * linearMomentDeficit z R - quadraticMomentDeficit z R := by
  rw [show transformedStepSubmodule g z R n = (productSub fun m : WittMultiIndex n => z.step (R - m.1 0)).map (homogeneousSubstitutionMatrix g n) from rfl,
    Truncation.dim_map_of_comap_bot (symPow_comap_bot_of_det_ne_zero hg n), rank_sigmaTensor, dim_top, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    sum_first_exponent (fun j => M.mass2 - size2 (z.step (R - j))) n]
  exact_mod_cast triangular_step_codim_sum_eq hz (q := n + 1) hn

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
