import Conjectures.Green12Variance.Link

/-!
# The low-moment bound for Green's ten-vertex Möbius ladder problem

Let `A` be a nonempty subset of a finite abelian group `G` with `N = |G|`, `m = |A|` and
`p = m / N`.  Put `f = 1_A / p`, `r(h) = 𝔼_t f(t) f(t + h)`, and

* `x = 𝔼 r² - 1`, `d = 𝔼 r³ - 1`,
* `z = 𝔼_{b,u} J(b,u)²` with `J(b,u) = 𝔼_a g(a,b)(f(a+u) - 1)` and `g(a,b) = r(b-a) - 1`
  (this is the sum of the sixth powers of the nonconstant Fourier coefficients of `f`).

The number `L(A)` of labelled tuples with `xᵢ + y_j ∈ A` for `j = i, i+1, i+2` modulo five
satisfies `L(A) / (p^15 N^10) ≥ 1 + 5 (x + x² + 2z - (√3/2) d²)`.
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Low-moment bound for the ten-vertex Möbius ladder.** -/
theorem green12_variance_bound (A : Finset G) (hA : A.Nonempty) :
    1 + 5 * (xx (fA A) + xx (fA A) ^ 2 + 2 * zz (fA A) - Real.sqrt 3 / 2 * dd (fA A) ^ 2) ≤
      (ladderCount A : ℝ) /
        (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 15 * (Fintype.card G : ℝ) ^ 10) := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have : Nonempty G := ⟨hA.choose⟩
  have hN : (0 : ℝ) < Fintype.card G := card_G_pos
  have h1 := E5_Phi_lower (expect_fA A hA) (fA_nonneg A)
  rw [← ladder_eq A hA] at h1
  have e : (ladderCount A : ℝ) * ((Fintype.card G : ℝ) / A.card) ^ 15 /
      (Fintype.card G : ℝ) ^ 10 = (ladderCount A : ℝ) /
        (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 15 * (Fintype.card G : ℝ) ^ 10) := by
    field_simp
  rw [e] at h1
  exact h1

/-- **Green's bound under the moment condition.**  If `3 d⁴ ≤ 4 (x + x² + 2z)²` then
`L(A) ≥ |A|^15 / |G|^5`. -/
theorem green12_of_moment_condition (A : Finset G) (hA : A.Nonempty)
    (hcond : 3 * dd (fA A) ^ 4 ≤ 4 * (xx (fA A) + xx (fA A) ^ 2 + 2 * zz (fA A)) ^ 2) :
    (A.card : ℝ) ^ 15 / (Fintype.card G : ℝ) ^ 5 ≤ (ladderCount A : ℝ) := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have : Nonempty G := ⟨hA.choose⟩
  have hN : (0 : ℝ) < Fintype.card G := card_G_pos
  have hx : 0 ≤ xx (fA A) := xx_nonneg (expect_fA A hA)
  have hz : 0 ≤ zz (fA A) := by
    unfold zz
    exact expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => sq_nonneg _))
  have hX : 0 ≤ xx (fA A) + xx (fA A) ^ 2 + 2 * zz (fA A) := by positivity
  have hsq : (Real.sqrt 3 / 2 * dd (fA A) ^ 2) ^ 2 ≤
      (xx (fA A) + xx (fA A) ^ 2 + 2 * zz (fA A)) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (Real.sqrt 3 / 2 * dd (fA A) ^ 2) ^ 2 = 3 / 4 * dd (fA A) ^ 4 := by
      rw [mul_pow, div_pow, h3]; ring
    rw [this]; linarith
  have hle : Real.sqrt 3 / 2 * dd (fA A) ^ 2 ≤ xx (fA A) + xx (fA A) ^ 2 + 2 * zz (fA A) :=
    le_of_sq_le_sq hsq hX
  have hmain := green12_variance_bound A hA
  have h1 : 1 ≤ (ladderCount A : ℝ) /
      (((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 15 * (Fintype.card G : ℝ) ^ 10) := by
    linarith
  rw [le_div_iff₀ (by positivity)] at h1
  have e : ((A.card : ℝ) / (Fintype.card G : ℝ)) ^ 15 * (Fintype.card G : ℝ) ^ 10 =
      (A.card : ℝ) ^ 15 / (Fintype.card G : ℝ) ^ 5 := by
    field_simp
  rw [e] at h1
  linarith

omit [AddCommGroup G] in
/-- The autocorrelation of `1_A / p` counts pairs in `A`. -/
lemma rk_fA [AddCommGroup G] (A : Finset G) (hA : A.Nonempty) (h : G) :
    rk (fA A) h = (Fintype.card G : ℝ) *
      ((univ.filter (fun t => t ∈ A ∧ t + h ∈ A)).card : ℝ) / (A.card : ℝ) ^ 2 := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have : Nonempty G := ⟨hA.choose⟩
  have hN : (0 : ℝ) < Fintype.card G := card_G_pos
  unfold rk
  rw [Fintype.expect_eq_sum_div_card]
  have : ∀ t : G, fA A t * fA A (t + h) = ((Fintype.card G : ℝ) / A.card) ^ 2 *
      (if t ∈ A ∧ t + h ∈ A then 1 else 0) := by
    intro t
    unfold fA
    by_cases h1 : t ∈ A <;> by_cases h2 : t + h ∈ A <;> simp [h1, h2]; ring
  simp only [this]
  rw [← Finset.mul_sum, Finset.sum_boole]
  field_simp

end Green12Variance
