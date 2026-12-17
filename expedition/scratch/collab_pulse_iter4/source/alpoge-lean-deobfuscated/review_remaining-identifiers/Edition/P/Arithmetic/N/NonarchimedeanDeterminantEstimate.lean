/- Reading edition
Expands the determinant of two linear combinations as a double sum and applies the
nonarchimedean inequality to bound it by coefficient and minor bounds.
-/

module
public import P.Arithmetic.W.WeightedHeightInequalityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29

private theorem nonarchimedean_sum_le3 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {ι : Type}
    (t : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ t, w (f i) ≤ C) : w (∑ i ∈ t, f i) ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hC
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (sup_le (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem det_linear_combinations_eq_sum {F : Type} [Field F] {A : Type} [Fintype A] (s s' α β : A → F) :
    (∑ a, α a * s a) * (∑ b, β b * s' b) - (∑ b, β b * s b) * (∑ a, α a * s' a) =
      ∑ a, ∑ b, α a * β b * (s a * s' b - s' a * s b) := by
  have hswap : (∑ b, β b * s b) * (∑ a, α a * s' a) = ∑ a, ∑ b, β b * s b * (α a * s' a) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [hswap, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem nonarchimedean_determinant_bound : NonarchimedeanDeterminantBound := by
  intro F _ w hw A _ s s' α β μ κ κ' hμ hκ hκ' hW hα hβ
  rw [det_linear_combinations_eq_sum]
  refine nonarchimedean_sum_le3 w hw _ _ (by positivity) fun a _ =>
    nonarchimedean_sum_le3 w hw _ _ (by positivity) fun b _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul (mul_le_mul (hα a) (hβ b) (w.nonneg _) hκ) (hW a b) (w.nonneg _) (mul_nonneg hκ hκ')

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
