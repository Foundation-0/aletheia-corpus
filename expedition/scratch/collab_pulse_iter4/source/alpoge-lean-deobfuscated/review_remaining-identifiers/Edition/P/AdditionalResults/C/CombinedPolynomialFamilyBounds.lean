/- Reading edition
Combines two families into a single family of multivariate polynomials indexed by a
disjoint sum and applies the supplied growth and polynomial estimates.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.H.HomogeneousCoefficientMatrixBounds
set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix CanonicalHeights2 CanonicalHeights2.P.HomogeneousCoefficientBounds
open Fintype (card)

theorem CanonicalHeights2.P.bound_of_combined_polynomial_families (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (finite_span_of_slot_degree_bounds : CanonicalHeights2.EffectiveHomogeneousNullstellensatz) : CanonicalHeights2.LocalHomogeneousMapBounds := by
  intro ι κ μ _ _ _ R δ β F G hR hz
  let s : κ ⊕ μ → MvPolynomial ι Q := Sum.elim (fun i => polynomialOfWordCoefficients (F i)) fun i => polynomialOfWordCoefficients (G i)
  obtain ⟨t, htSub, hm⟩ := finite_span_of_slot_degree_bounds ι R (Set.range s) (by omega) (by
      rintro _ ⟨i | i, rfl⟩
      exacts [⟨δ, by omega, word_polynomial_isHomogeneous _⟩, ⟨β, by omega, word_polynomial_isHomogeneous _⟩]) fun y h =>
    hz y (funext fun i => (eval_word_polynomial y (G i)).symm.trans (h _ ⟨.inr i, rfl⟩))
      (funext fun i => (eval_word_polynomial y (F i)).symm.trans (h _ ⟨.inl i, rfl⟩))
  have x1 := slot_degree_growth_bounds.2.1 1 R
  have hBase := slot_degree_growth_bounds.2.2.1 1 R (slotDegree 1 R) le_rfl
  rw [one_add_one_eq_two] at hBase
  generalize slotDegree 1 R = x at htSub x1 hBase
  generalize slotDegree 2 R = Y at hBase ⊢
  have hxBound : 4 ≤ x ∧ card ι ≤ x ∧ δ ≤ x ∧ β ≤ x := by
    clear hBase
    omega
  have x0 : 0 < x := lt_of_lt_of_le four_pos hxBound.1
  obtain ⟨W, _, _, c, γ, j, M, hWSpec, c1, c2, hCBound, hM, d0⟩ := exists_invertible_coefficient_matrix t s hm
  obtain ⟨n1, hnOne⟩ := card_and_factorial_mul_le_tower_factorial x t (card ι) (card W) hxBound.1 htSub hxBound.2.1 hWSpec
  replace n1 := n1.trans hBase
  replace hnOne := hnOne.trans hBase
  clear hBase
  refine ⟨M.det, d0, fun k hk => ?_, fun v => ?_⟩
  · rw [det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem k _) (prod_mem fun i _ => ?_)
    rw [hM]
    generalize j (σ i) = q
    rcases q with l | l
    exacts [coeff_monomial_mul_mem_ground k _ (fun w => hk (some (.inl (l, w)))) _ _, coeff_monomial_mul_mem_ground k _ (fun w => hk (some (.inr (l, w)))) _ _]
  have hOneLeDigit : 1 ≤ localSupNorm v (co F G) := (map_one v).ge.trans (val_le_coord_sup v (co F G) none)
  have hZeroLe := zero_le_one.trans hOneLeDigit
  have hWtLe : ∀ e ≤ x, wt v (card ι ^ e) * localSupNorm v (co F G) ≤ wt v (x ^ x) * localSupNorm v (co F G) := fun e h =>
    mul_le_mul_of_nonneg_right (wt_mono2 v ((Nat.pow_le_pow_left hxBound.2.1 e).trans (Nat.pow_le_pow_right x0 h))) hZeroLe
  have en : ∀ a b, v (M a b) ≤ wt v (x ^ x) * localSupNorm v (co F G) := fun a b => by
    rw [hM]
    generalize j a = q
    rcases q with l | l
    · exact (val_coeff_monomial_mul_le v (F l) _ hZeroLe (fun w => val_le_coord_sup v (co F G) (some (.inl (l, w)))) _ _).trans (hWtLe δ hxBound.2.2.1)
    · exact (val_coeff_monomial_mul_le v (G l) _ hZeroLe (fun w => val_le_coord_sup v (co F G) (some (.inr (l, w)))) _ _).trans (hWtLe β hxBound.2.2.2)
  have hOneLeWt : 1 ≤ wt v (x ^ x) * localSupNorm v (co F G) := hOneLeDigit.trans (le_mul_of_one_le_left hZeroLe (one_le_wt v (pow_pos x0 x)))
  have tot : wt v (card W).factorial * (wt v (x ^ x) * localSupNorm v (co F G)) ^ card W ≤ wt v Y * localSupNorm v (co F G) ^ Y := by
    rw [mul_pow, ← mul_assoc, ← wt_mul_pow]
    exact mul_le_mul (wt_mono2 v hnOne) (pow_le_pow_right₀ hOneLeDigit n1) (pow_nonneg hZeroLe _) (wt_nonneg v _)
  generalize wt v (x ^ x) * localSupNorm v (co F G) = E at en hOneLeWt tot
  generalize wt v Y * localSupNorm v (co F G) ^ Y = K at tot ⊢
  refine ⟨(det_le_wt_factorial_mul_prod v M (fun _ => E) en).trans (by rw [Finset.prod_const, Finset.card_univ]; exact tot), fun y hy hG => ?_⟩
  obtain ⟨i0, hiZero⟩ := Function.ne_iff.1 hy
  have : Nonempty ι := ⟨i0⟩
  obtain ⟨i, hi⟩ : ∃ i, v (y i) = localSupNorm v y := exists_eq_ciSup_of_finite (f := fun i => v (y i))
  have m0 : 0 < localSupNorm v y := (v.pos hiZero).trans_le (val_le_coord_sup v y i0)
  obtain ⟨w, hw⟩ := c2 (Finsupp.single i t) (Finsupp.degree_single _ _)
  obtain ⟨z, hz⟩ : ∃ z : W → Q, ∀ b, z b = eval y (monomial (c b) 1) := ⟨_, fun _ => rfl⟩
  have hValEq : v (z w) = localSupNorm v y ^ t := by rw [hz, hw, ← X_pow_eq_monomial, map_pow, eval_X, map_pow, hi]
  have hom : ∀ (P : MvPolynomial ι Q) d, P.IsHomogeneous d → ∑ b, z b • P.coeff (c b) = if d = t then eval y P else 0 := fun P d hP => by
    split_ifs with q
    · rw [q] at hP
      refine Eq.trans ?_ (congrArg (eval y) (hCBound P hP)).symm
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hz, eval_monomial, eval_monomial, one_mul, smul_eq_mul, mul_comm]
    · exact Finset.sum_eq_zero fun b _ => by rw [hP.coeff_eq_zero fun e => q (e.symm.trans (c1 b)), smul_zero]
  have hNonneg : 0 ≤ localSupNorm v y ^ t * localSupNorm v (F *ᵥ tensorPower δ y) / localSupNorm v y ^ δ :=
    div_nonneg (mul_nonneg (pow_pos m0 t).le (coord_sup_nonneg v _)) (pow_pos m0 δ).le
  have hb : ∀ a, v (∑ b, z b • M a b) ≤ localSupNorm v y ^ t * localSupNorm v (F *ᵥ tensorPower δ y) / localSupNorm v y ^ δ := fun a => by
    simp only [hM]
    generalize j a = q
    rcases q with l | l
    · change v (∑ b, z b • (monomial (γ a) 1 * polynomialOfWordCoefficients (F l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (word_polynomial_isHomogeneous (F l)))]
      split_ifs with q
      · rw [map_mul, map_mul, eval_word_polynomial, le_div_iff₀ (pow_pos m0 δ), ← q, pow_add, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (val_monomial_le_coord_sup_pow v y _) (pow_pos m0 δ).le) (val_le_coord_sup v (F *ᵥ tensorPower δ y) l) (v.nonneg _)
          (mul_nonneg (pow_pos m0 _).le (pow_pos m0 δ).le)
      · exact (map_zero v).trans_le hNonneg
    · change v (∑ b, z b • (monomial (γ a) 1 * polynomialOfWordCoefficients (G l)).coeff (c b)) ≤ _
      rw [hom _ _ ((isHomogeneous_monomial 1 rfl).mul (word_polynomial_isHomogeneous (G l)))]
      have hDotZero : G l ⬝ᵥ tensorPower β y = 0 := congrFun hG l
      rw [map_mul, eval_word_polynomial, hDotZero, mul_zero, ite_self]
      exact (map_zero v).trans_le hNonneg
  have dl := det_le_wt_factorial_mul_prod v (M.updateCol w fun a => ∑ b, z b • M a b)
    (fun b => E * if b = w then localSupNorm v y ^ t * localSupNorm v (F *ᵥ tensorPower δ y) / localSupNorm v y ^ δ else 1) fun a b => by
      rw [updateCol_apply]
      split_ifs
      · exact (hb a).trans (le_mul_of_one_le_left hNonneg hOneLeWt)
      · exact (en a b).trans_eq (mul_one E).symm
  rw [det_updateCol_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    smul_eq_mul, map_mul, hValEq, ← mul_assoc] at dl
  have d2 := dl.trans (mul_le_mul_of_nonneg_right tot hNonneg)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos m0 δ), mul_assoc, mul_left_comm K] at d2
  exact le_of_mul_le_mul_left d2 (pow_pos m0 t)
