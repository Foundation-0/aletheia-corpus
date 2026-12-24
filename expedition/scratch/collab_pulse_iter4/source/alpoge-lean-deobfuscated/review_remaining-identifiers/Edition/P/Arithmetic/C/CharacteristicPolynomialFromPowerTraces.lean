/- Reading edition
Uses a recurrence expressing characteristic polynomial coefficients through traces of
powers to bound polynomial size in terms of the frame degree and trace sizes.
-/

module
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.F.FrameCharacteristicPolynomialIdentities

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Good G)
  {b : ℕ}
include hG

omit hG in
private theorem char_poly_coeff_trace_recurrence {η : Frame F K} {u : K} (hu : η.IsIntegralOverParameter u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.degree3) :
    (η.charPoly u).coeff (η.degree3 - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.charPoly u).coeff (η.degree3 - k) * η.tracePoly (u ^ (r - k)) := by
  rw [hu.charPoly_newton_identity hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.IsIntegralOverParameter.char_poly_size_le_double_jump {η : Frame F K} {u : K} (hu : η.IsIntegralOverParameter u) (hη : η.degree3 ≤ b)
    (h : ∀ j < η.degree3, (scaledHeightSize F J).doubleCoverPoly.size (η.tracePoly (u ^ (j + 1))) ≤ b) :
    (scaledHeightSize F J).bivariatePolySize.size (η.charPoly u) ≤ jump2 G b := by
  set ν := scaledHeightSize F J
  set n := η.degree3
  have key : ∀ r, r ≤ n → ν.doubleCoverPoly.size ((η.charPoly u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.charPoly u).coeff (n - 0) = 1 := by
        have hm := (η.charPoly_monic u).leadingCoeff
        rw [leadingCoeff, η.natDegree_charPoly] at hm
        exact hm
      rw [h1]
      exact ν.doubleCoverPoly.one_le_bound3 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.doubleCoverPoly.size ((η.charPoly u).coeff (n - k) * η.tracePoly (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.doubleCoverPoly.size ((η.charPoly u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.doubleCoverPoly.size (η.tracePoly (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.of_le2 i this
      exact ν.doubleCoverPoly.val_prod_le_add hG h₁ h₂
    have hs := ν.doubleCoverPoly.val_sum_le_log_card hG (hG.of_le2 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.doubleCoverPoly.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.polySize_C_le _).trans ?_
      rw [ν.bounded_add10]
      show (scaledHeightSize F J).size ((r : F))⁻¹ ≤ _
      rw [scaled_height_size_inv]
      exact hG.of_le2 _ (((scaledHeightSize F J).size_natCast_le r).trans (hrn.trans hη))
    rw [char_poly_coeff_trace_recurrence hu hr0 hrn, hi]
    exact ν.doubleCoverPoly.val_prod_le_add hG hc hs
  have hcoeff : ∀ j, ν.doubleCoverPoly.size ((η.charPoly u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.natDegree_charPoly]; omega)]
      exact ν.doubleCoverPoly.size_zero_le_iterate hG
  have hDegLe : (η.charPoly u).natDegree ≤ G^[3 * b] b := by
    rw [η.natDegree_charPoly]
    exact hG.of_le2 _ hη
  have hP : ν.bivariatePolySize.size (η.charPoly u) ≤ G^[3 * b + 1] b := ν.doubleCoverPoly.polySize_le_of_degree_coeff_bound hG hDegLe hcoeff
  refine hP.trans (hG.iterate_le_jump ?_)
  have h3 : 3 ≤ G^[2] b := hG.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.of_le2 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.add_one_le_iterate_succ (hG.val_prod_le_add h3 hb)
  exact hG.up h4 (by norm_num)

end ArithmeticCore.FrobeniusProjectiveFiltration
