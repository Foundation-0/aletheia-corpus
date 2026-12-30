import Mathlib
import ZilberPink.Siegel.SizeStatements
import ZilberPink.Siegel.WeaklySpecial.ComparableInverse
import ZilberPink.Siegel.WeaklySpecial.WeightedAnnihilator
import ZilberPink.Siegel.WeaklySpecial.WeightedComparison

set_option autoImplicit false
namespace SiegelZilberPink

open Matrix

private lemma kronecker_inv_mulVec_apply {κ : Type} [Fintype κ] [DecidableEq κ]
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

private lemma kronecker_inv_quadratic {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_inv_mulVec_apply Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem integral_matrices_bounded_weighted_form : S5 := by
  intro κ _ _ c hc
  obtain ⟨c', hc', hS1⟩ := S1_holds κ c hc
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  obtain ⟨C₂, hS2⟩ := S2_holds (κ × κ) (c₀ ^ 2) (by positivity)
  refine ⟨Real.sqrt C₂ / c₀, ?_⟩
  intro Q χ ν 𝒜 hW hν htr A hA hspan i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have hW₀ : ComparableToWeights c₀ Q χ := (S3_holds κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have hWinv₀ : ComparableToWeights c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (S3_holds κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : ComparableToWeights (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((S3_holds κ κ c₀ Q χ hc₀ hW₀).2 Q⁻¹ _ hWinv₀).1
  set T := ν / c₀ ^ 2 with hTdef
  have hT : 0 < T := by positivity
  have hvanish : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l hkl
    by_contra hne
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero hne
        omega
      exact_mod_cast h1
    have hlow := hK.2.2.2 fun p : κ × κ => intMatrixToReal B p.1 p.2
    rw [kronecker_inv_quadratic Q (intMatrixToReal B) hQ] at hlow
    have hsingle := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * intMatrixToReal B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have hkey : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left hsingle (sq_nonneg c₀)
      have ht := htr B hB
      simp only [intMatrixToReal, map_apply] at this hlow ht
      linarith
    have hl := hχ l
    have hkey' : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right hkey hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have hzero : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => intMatrixToReal A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [kronecker_inv_mulVec_apply Q (intMatrixToReal A) hQ]
    have hkl : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [hTdef]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨B, hB, rfl⟩
      simp [intMatrixToReal, hvanish B hB l k hkl]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => intMatrixToReal A p.1 p.2) T ν hK hT
    (by rw [kronecker_inv_quadratic Q (intMatrixToReal A) hQ]; exact htr A hA) hzero (i, j)
  simp only [intMatrixToReal, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [hTdef]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end SiegelZilberPink
