import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights

variable {A : Host} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma gram_row_sum (S : Window A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

private lemma gam_self_le (S : Window A n) (c : σ × Fin n → ℝ) :
    Gam S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.κ_nonneg
  have step : Gam S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold Gam
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold gram
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgle : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgle hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => gram_row_sum S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma gramDist_sq_le (S : Window A n) (a b : σ × Fin n → ℝ≥0) :
    gd S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := gam_self_le S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.κ_nonneg; positivity
  unfold gd
  by_cases h0 : 0 ≤ Gam S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma gramDist_zero_le (S : Window A n) (a : σ × Fin n → ℝ≥0) :
    gd S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.κ_nonneg
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : gd S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (gramDist_sq_le S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma gramDist_self (S : Window A n) (a : σ × Fin n → ℝ≥0) : gd S a a = 0 := by
  simp [gd, Gam]

theorem gramBoundsOf : GramBoundsOf := fun S _ _ _ a b =>
  ⟨gramDist_sq_le S a b, gramDist_zero_le S a, gramDist_self S a⟩

end AbcNumberFields.DegreeFree.Layer
