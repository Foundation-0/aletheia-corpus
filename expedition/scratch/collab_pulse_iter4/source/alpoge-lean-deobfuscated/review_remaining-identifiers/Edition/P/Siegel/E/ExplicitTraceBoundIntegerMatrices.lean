/- Reading edition
Bounds entries of an integer matrix A in a family with bounded twisted trace when
the adjoint Q⁻¹ Aᵀ Q lies in the real span of the family. The proof uses a Kronecker
trace identity and weighted bounds for the inverse and the masked coordinates.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.E.ExplicitMaskedQuadraticCoordinateBound
import P.Siegel.D.DominanceClosurePropertiesOfForms

set_option autoImplicit false
namespace Siegel2

open Matrix

private lemma kronecker_mulVec_entry {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma kronecker_quadratic_eq_trace {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_mulVec_entry Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem explicit_integer_entry_trace_bound : ExplicitIntegerTraceBound := by
  intro κ _ _ c hc R₀ hR hκ hcR
  obtain ⟨c', hInvCPrimeLeE, hc', hS1⟩ := explicit_inverse_weighted_estimate κ c hc R₀ hR hκ hcR
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  have hInvLeE : c₀⁻¹ ≤ GrowthBounds.E 1 R₀ := GrowthBounds.inv_min_le (GrowthBounds.real_le_E_of_le_base 1 hcR) hInvCPrimeLeE
  obtain ⟨C₂, hC2LeE, hS2⟩ := explicit_weighted_coordinate_bound (κ × κ) (c₀ ^ 2) (by positivity) _ (hR.E 2) (GrowthBounds.up (GrowthBounds.card_self_prod_le_E_one hR hκ))
    (GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  rw [GrowthBounds.E_comp] at hC2LeE
  refine ⟨Real.sqrt C₂ / c₀, GrowthBounds.real_le_E_succ_of_abs_le (k := 4) hR (by have := GrowthBounds.real_le_E_of_le_E (k := 4) hInvLeE; have := GrowthBounds.real_le_E_of_le_E (k := 4) hC2LeE; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), ?_⟩
  clear hInvLeE hInvCPrimeLeE hC2LeE hcR hκ hR
  intro Q χ ν 𝒜 hW hν hFamilyCond A hA hACond i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have hQEstimate : LaurentPoly c₀ Q χ := (dominance_closure_properties κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have hInvQEstimate : LaurentPoly c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (dominance_closure_properties κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : LaurentPoly (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((dominance_closure_properties κ κ c₀ Q χ hc₀ hQEstimate).2 Q⁻¹ _ hInvQEstimate).1
  set T := ν / c₀ ^ 2 with hTDef
  have hT : 0 < T := by positivity
  have hEntryZeroOfWeightGap : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l hChiLt
    by_contra hNonzero
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero hNonzero
        omega
      exact_mod_cast h1
    have hQuadraticEstimate := hK.2.2.2 fun p : κ × κ => intMatrixToReal2 B p.1 p.2
    rw [kronecker_quadratic_eq_trace Q (intMatrixToReal2 B) hQ] at hQuadraticEstimate
    have hTermLeSum := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * intMatrixToReal2 B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have hWeightedEntrySqLe : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left hTermLeSum (sq_nonneg c₀)
      have ht := hFamilyCond B hB
      simp only [intMatrixToReal2, map_apply] at this hQuadraticEstimate ht
      linarith
    have hl := hχ l
    have hEntrySqMulLe : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right hWeightedEntrySqLe hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have hSmallWeightRatio : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => intMatrixToReal2 A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [kronecker_mulVec_entry Q (intMatrixToReal2 A) hQ]
    have hChiLt : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [hTDef]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ hACond
    · rintro _ ⟨B, hB, rfl⟩
      simp [intMatrixToReal2, hEntryZeroOfWeightGap B hB l k hChiLt]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => intMatrixToReal2 A p.1 p.2) T ν hK hT
    (by rw [kronecker_quadratic_eq_trace Q (intMatrixToReal2 A) hQ]; exact hFamilyCond A hA) hSmallWeightRatio (i, j)
  simp only [intMatrixToReal2, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [hTDef]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end Siegel2
