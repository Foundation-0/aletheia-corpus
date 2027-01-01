import Erdos1183.CleanLines

/-! Average the incidence count through the origin over all
translations by I. The resulting lines are a subset of the
affine variance sum. -/
namespace Erdos1183.Fast
open Finset
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def cone (Y I : Finset K) := (Y ×ˢ I).filter fun p => p.1 * p.2 ∈ I

omit [Fintype K] in
theorem cone_hits (Y I U : Finset K)
    (h : ∀ x ∈ I, ∀ y ∈ I, x+y ∈ U) :
    (I.card : ℝ) * (cone Y I).card ≤ ∑ l ∈ Y ×ˢ I, lineHits I U l := by
  have he : ((cone Y I).card : ℝ) = ∑ m ∈ Y, ∑ x ∈ I, hit I (m*x) := by
    calc
      _ = ∑ p ∈ Y ×ˢ I, hit I (p.1*p.2) := by simp only [cone,hit,sum_boole]
      _ = _ := sum_product Y I (fun p => hit I (p.1*p.2))
  rw [he,mul_sum,sum_product]
  refine sum_le_sum fun m _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  refine sum_le_sum fun x _ => ?_
  by_cases hx : m*x ∈ I
  · have hy : point (m,b) x ∈ U := h _ hx _ hb
    simp [hit,hx,hy]
  · simp only [hit,hx,ite_false]
    split <;> norm_num

theorem cone_discrepancy (Y I U : Finset K)
    (h : ∀ x ∈ I, ∀ y ∈ I, x+y ∈ U) :
    (Fintype.card K:ℝ)*I.card*(cone Y I).card - Y.card*(I.card:ℝ)^2*U.card ≤
      ∑ l ∈ Y ×ˢ I, discrepancy I U l := by
  simp only [discrepancy,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_product,
    Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left (cone_hits Y I U h)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]

theorem cone_variance (Y I U : Finset K) (Q : ℕ) :
    (Q:ℝ)^2*(Fintype.card K:ℝ)^2 * (∑ l ∈ Y ×ˢ I, discrepancy I U l) ≤
    (Q:ℝ)^4*((Fintype.card K:ℝ)^3 * I.card * U.card) +
      (Y.card:ℝ)*I.card*(Fintype.card K:ℝ)^4 := by
  let p : ℝ := Fintype.card K
  let q : ℝ := Q
  have hd (z : ℝ) : q^2*p^2*z ≤ q^4*(z^2)+p^4 := by
    linarith only [sq_nonneg (q^2*z-p^2),sq_nonneg (q^2*z+p^2)]
  have hs : ∑ l ∈ Y ×ˢ I, discrepancy I U l ^ 2 ≤ p^3 * I.card * U.card :=
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (variance I U)
  calc
    _ ≤ ∑ l ∈ Y ×ˢ I, (q^4 * (discrepancy I U l)^2 + p^4) := by
      rw [mul_sum]
      exact sum_le_sum fun _ _ => hd _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl
end
end Erdos1183.Fast
