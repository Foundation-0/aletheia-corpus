/- Reading edition
Bounds the valuation of a partial residue sum times a product of maxima by the Gauss norm
of the Lagrange-type polynomial, first at the origin then at any centre by translation.
-/

import P.SurfaceInequalities.G.GaussNormProductLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

namespace GaussNormAtZero

open Polynomial Finset
open scoped NNReal Classical

variable {k : Type} [Field k] {β : Valuation k ℝ≥0} {ρ : ℝ}

theorem lagrange_partial_bound_at_zero (H : GaussNormProperties β 0 ρ) (hρ : 0 < ρ) {s : ℕ} (b r : Fin s → k) :
    (β (∑ i with (β (b i) : ℝ) < ρ, r i) : ℝ) * ∏ j, max ρ (β (b j) : ℝ) ≤
      ρ * taylorGaussNorm (valuationReal β) (partialFractionNumerator b r) 0 ρ := by
  have hsplit := lagrange_poly_split b r (fun i => (β (b i) : ℝ) < ρ)
  have e1 : ∏ j, max ρ (β (b j) : ℝ) =
      (∏ j with (β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ)) *
        ∏ j with ¬(β (b j) : ℝ) < ρ, max ρ (β (b j) : ℝ) :=
    (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e1]
  set I := univ.filter (fun i => (β (b i) : ℝ) < ρ) with hI
  set O := univ.filter (fun i => ¬(β (b i) : ℝ) < ρ) with hO
  set innerPoly := ∏ j ∈ I, (X - C (b j)) with hQSpec14
  set outerPoly := ∏ j ∈ O, (X - C (b j)) with hOuterPolyDef
  set P := ∑ i ∈ I, C (r i) * ∏ j ∈ I.erase i, (X - C (b j)) with hP
  set R := ∑ i ∈ O, C (r i) * ∏ j ∈ O.erase i, (X - C (b j)) with hR
  rcases I.eq_empty_or_nonempty with hIe | hNeTop3
  · rw [hIe, sum_empty, map_zero, NNReal.coe_zero, zero_mul]
    exact mul_nonneg hρ.le (gauss_norm_nonneg_at_zero H _)
  have hBetaLtRho : ∀ j ∈ I, (β (b j) : ℝ) < ρ := fun j hj => (mem_filter.1 hj).2
  have hRhoLeBeta : ∀ j ∈ O, ρ ≤ (β (b j) : ℝ) := fun j hj => not_lt.1 (mem_filter.1 hj).2
  have hm : 1 ≤ I.card := card_pos.2 hNeTop3
  have hProdMaxEqPow : ∏ j ∈ I, max ρ (β (b j) : ℝ) = ρ ^ I.card := by
    rw [prod_congr rfl fun j hj => max_eq_left (hBetaLtRho j hj).le, prod_const]
  have hInnerNormEq : taylorGaussNorm (valuationReal β) innerPoly 0 ρ = ρ ^ I.card := by rw [gauss_norm_prod_x_sub_c H b I, hProdMaxEqPow]
  have hOuterNorm : taylorGaussNorm (valuationReal β) outerPoly 0 ρ = ∏ j ∈ O, (β (b j) : ℝ) := by
    rw [gauss_norm_prod_x_sub_c H b O]
    exact prod_congr rfl fun j hj => max_eq_right (hRhoLeBeta j hj)
  have hout : ∏ j ∈ O, max ρ (β (b j) : ℝ) = taylorGaussNorm (valuationReal β) outerPoly 0 ρ := by
    rw [gauss_norm_prod_x_sub_c H b O]
  rw [hProdMaxEqPow, hout]
  have hS : (β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) ≤ taylorGaussNorm (valuationReal β) P 0 ρ := by
    have h := weighted_coeff_le_gauss_norm H P (I.card - 1)
    rwa [hP, lagrange_sum_top_coeff b r I hNeTop3] at h
  have hF0 := gauss_norm_nonneg_at_zero H (partialFractionNumerator b r)
  have hOuterNonneg := gauss_norm_nonneg_at_zero H outerPoly
  have hP0 := gauss_norm_nonneg_at_zero H P
  have hProdNormLe : taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ ≤ taylorGaussNorm (valuationReal β) (partialFractionNumerator b r) 0 ρ := by
    by_contra hlt
    rw [not_le] at hlt
    have hRNormNonneg := gauss_norm_nonneg_at_zero H R
    have hPQ : taylorGaussNorm (valuationReal β) (P * outerPoly) 0 ρ = taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ :=
      H.mul _ _
    have hRInnerNormEq : taylorGaussNorm (valuationReal β) (R * innerPoly) 0 ρ = taylorGaussNorm (valuationReal β) R 0 ρ * ρ ^ I.card := by
      rw [H.mul, hInnerNormEq]
    have hPOuterEq : P * outerPoly = partialFractionNumerator b r - R * innerPoly := by rw [hsplit]; ring
    have hRInnerEq : R * innerPoly = partialFractionNumerator b r - P * outerPoly := by rw [hsplit]; ring
    have h1 := gauss_norm_sub_le_max H (partialFractionNumerator b r) (R * innerPoly)
    rw [← hPOuterEq, hPQ, hRInnerNormEq] at h1
    have h2 := gauss_norm_sub_le_max H (partialFractionNumerator b r) (P * outerPoly)
    rw [← hRInnerEq, hPQ, hRInnerNormEq, max_eq_right hlt.le] at h2
    have hNormMulLe3 :
        taylorGaussNorm (valuationReal β) R 0 ρ * ρ ^ I.card ≤ taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ := h2
    have hNormMulGe :
        taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ ≤ taylorGaussNorm (valuationReal β) R 0 ρ * ρ ^ I.card := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have hProdNormPos : 0 < taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ := lt_of_le_of_lt hF0 hlt
    have hRNormPos : 0 < taylorGaussNorm (valuationReal β) R 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : taylorGaussNorm (valuationReal β) R 0 ρ = 0 := le_antisymm h hRNormNonneg
      rw [h0, zero_mul] at hNormMulGe
      linarith
    have hPNormPos : 0 < taylorGaussNorm (valuationReal β) P 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : taylorGaussNorm (valuationReal β) P 0 ρ = 0 := le_antisymm h hP0
      rw [h0, zero_mul] at hProdNormPos
      exact lt_irrefl _ hProdNormPos
    have hOuterNormPos : 0 < taylorGaussNorm (valuationReal β) outerPoly 0 ρ := by
      by_contra h
      rw [not_lt] at h
      have h0 : taylorGaussNorm (valuationReal β) outerPoly 0 ρ = 0 := le_antisymm h hOuterNonneg
      rw [h0, mul_zero] at hProdNormPos
      exact lt_irrefl _ hProdNormPos
    have hex := exists_weighted_coeff_eq_gauss_norm H P
    set minIdx := Nat.find hex with hFindEq
    have hj0 : (β (P.coeff minIdx) : ℝ) * ρ ^ minIdx = taylorGaussNorm (valuationReal β) P 0 ρ := Nat.find_spec hex
    have hTermLtNorm : ∀ i < minIdx, (β (P.coeff i) : ℝ) * ρ ^ i < taylorGaussNorm (valuationReal β) P 0 ρ :=
      fun i hi => lt_of_le_of_ne (weighted_coeff_le_gauss_norm H P i) (Nat.find_min hex hi)
    have hMinIdxLtCard : minIdx < I.card := by
      by_contra h
      rw [not_lt] at h
      have hc0 : P.coeff minIdx = 0 := lagrange_sum_coeff_eq_zero b r I minIdx h
      rw [hc0, map_zero, NNReal.coe_zero, zero_mul] at hj0
      linarith
    have hc : (partialFractionNumerator b r).coeff minIdx = P.coeff minIdx * outerPoly.coeff 0 +
        ((∑ x ∈ (antidiagonal minIdx).erase (minIdx, 0), P.coeff x.1 * outerPoly.coeff x.2) +
          (R * innerPoly).coeff minIdx) := by
      rw [hsplit, coeff_add, coeff_mul P outerPoly,
        ← add_sum_erase _ _ (show (minIdx, 0) ∈ antidiagonal minIdx from mem_antidiagonal.2 (add_zero minIdx))]
      ring
    have hRhoPowPos : 0 < ρ ^ minIdx := pow_pos hρ _
    have hc1 : (β (P.coeff minIdx * outerPoly.coeff 0) : ℝ) * ρ ^ minIdx =
        taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ := by
      rw [map_mul, NNReal.coe_mul, hOuterPolyDef, valuation_coeff_zero_prod_x_sub_c, ← hOuterNorm, ← hj0]
      ring
    have hbound : ∀ y : k, (β y : ℝ) * ρ ^ minIdx < taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ →
        β y < β (P.coeff minIdx * outerPoly.coeff 0) := by
      intro y hy
      rw [← hc1] at hy
      exact_mod_cast lt_of_mul_lt_mul_right hy hRhoPowPos.le
    have hBetaCoeffPos : 0 < β (P.coeff minIdx * outerPoly.coeff 0) := by
      have h : (0 : ℝ) < β (P.coeff minIdx * outerPoly.coeff 0) := by
        by_contra h
        rw [not_lt] at h
        have h0 : (β (P.coeff minIdx * outerPoly.coeff 0) : ℝ) = 0 := le_antisymm h (NNReal.coe_nonneg _)
        rw [h0, zero_mul] at hc1
        linarith
      exact_mod_cast h
    have hA : β (∑ x ∈ (antidiagonal minIdx).erase (minIdx, 0), P.coeff x.1 * outerPoly.coeff x.2) <
        β (P.coeff minIdx * outerPoly.coeff 0) := by
      apply Valuation.map_sum_lt' _ hBetaCoeffPos
      intro x hx
      apply hbound
      obtain ⟨hxNe, hx'⟩ := mem_erase.1 hx
      have hsum := mem_antidiagonal.1 hx'
      have hx1 : x.1 < minIdx := by
        obtain ⟨a, a'⟩ := x
        simp only [ne_eq, Prod.mk.injEq] at hxNe hsum ⊢
        omega
      have e : ρ ^ minIdx = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := hTermLtNorm x.1 hx1
      have h2 := weighted_coeff_le_gauss_norm H outerPoly x.2
      have hn : 0 ≤ (β (P.coeff x.1) : ℝ) * ρ ^ x.1 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (P.coeff x.1) : ℝ) * β (outerPoly.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (outerPoly.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ ((β (P.coeff x.1) : ℝ) * ρ ^ x.1) * taylorGaussNorm (valuationReal β) outerPoly 0 ρ :=
          mul_le_mul_of_nonneg_left h2 hn
        _ < taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ := mul_lt_mul_of_pos_right h1 hOuterNormPos
    have hB : β ((R * innerPoly).coeff minIdx) < β (P.coeff minIdx * outerPoly.coeff 0) := by
      rw [coeff_mul]
      apply Valuation.map_sum_lt' _ hBetaCoeffPos
      intro x hx
      apply hbound
      have hsum := mem_antidiagonal.1 hx
      have hx2 : x.2 < I.card := by omega
      have e : ρ ^ minIdx = ρ ^ x.1 * ρ ^ x.2 := by rw [← pow_add, hsum]
      have h1 := weighted_coeff_le_gauss_norm H R x.1
      have h2 : (β (innerPoly.coeff x.2) : ℝ) * ρ ^ x.2 < ρ ^ I.card :=
        prod_coeff_mul_pow_lt H hρ b I hBetaLtRho x.2 hx2
      have hn : 0 ≤ (β (innerPoly.coeff x.2) : ℝ) * ρ ^ x.2 :=
        mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)
      rw [map_mul, NNReal.coe_mul, e]
      calc (β (R.coeff x.1) : ℝ) * β (innerPoly.coeff x.2) * (ρ ^ x.1 * ρ ^ x.2)
          = ((β (R.coeff x.1) : ℝ) * ρ ^ x.1) * ((β (innerPoly.coeff x.2) : ℝ) * ρ ^ x.2) := by ring
        _ ≤ taylorGaussNorm (valuationReal β) R 0 ρ * ((β (innerPoly.coeff x.2) : ℝ) * ρ ^ x.2) :=
          mul_le_mul_of_nonneg_right h1 hn
        _ < taylorGaussNorm (valuationReal β) R 0 ρ * ρ ^ I.card := mul_lt_mul_of_pos_left h2 hRNormPos
        _ ≤ taylorGaussNorm (valuationReal β) P 0 ρ * taylorGaussNorm (valuationReal β) outerPoly 0 ρ := hNormMulLe3
    have hfr : β ((partialFractionNumerator b r).coeff minIdx) = β (P.coeff minIdx * outerPoly.coeff 0) := by
      rw [hc, add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (Valuation.map_add_lt _ hA hB)
    have hlast := weighted_coeff_le_gauss_norm H (partialFractionNumerator b r) minIdx
    rw [hfr, hc1] at hlast
    linarith
  have hRhoPowSplit : ρ ^ I.card = ρ * ρ ^ (I.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hRhoPowSplit]
  have hS' := mul_le_mul_of_nonneg_right hS hOuterNonneg
  have hk' := mul_le_mul_of_nonneg_left (le_trans hS' (by nlinarith [hProdNormLe])) hρ.le
  calc (β (∑ i ∈ I, r i) : ℝ) * (ρ * ρ ^ (I.card - 1) * taylorGaussNorm (valuationReal β) outerPoly 0 ρ)
      = ρ * ((β (∑ i ∈ I, r i) : ℝ) * ρ ^ (I.card - 1) * taylorGaussNorm (valuationReal β) outerPoly 0 ρ) := by ring
    _ ≤ ρ * taylorGaussNorm (valuationReal β) (partialFractionNumerator b r) 0 ρ := hk'

end GaussNormAtZero

open GaussNormAtZero in
theorem partial_fraction_bound_proof : PartialFractionStep := by
  intro hPL k _ β s b r c ρ hρ
  have H0 := hPL k β 0 ρ hρ
  have Hc := hPL k β c ρ hρ
  have key := lagrange_partial_bound_at_zero H0 hρ (fun i => b i - c) r
  rw [gauss_norm_taylor_shift Hc H0, taylor_lagrange_poly]
  convert key using 2
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Valuation.map_sub_swap]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
