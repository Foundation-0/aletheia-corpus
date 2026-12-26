/- Reading edition
Shows that variables, the constant one and the linear form one plus a sum of variables are
nonzero bounded integer polynomials, with coefficient sums controlled by the number of
terms.
-/

import P.Arithmetic.M.MinorBoundQuotientStatementsPart2

noncomputable section
namespace ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open ArithmeticCore.V.Vojta (Bounded2 Exceptional2 IsTangentData tangentLogMinor)
open Fintype (card)

theorem sum_nat_abs_coeff_add_le11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

theorem sum_nat_abs_coeff_one_add_sum_X_le2 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (sum_nat_abs_coeff_add_le11) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := sum_nat_abs_coeff_add_le11 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

theorem bounded_one_add_sum_X {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded2 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨?_, (sum_nat_abs_coeff_one_add_sum_X_le2 f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]; omega

theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

theorem bounded_one {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩

theorem one_add_sum_X_ne_zero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

theorem bounded_mono147 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded2 e H) (he : e ≤ e') :
    Bounded2 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

end ArithmeticCore.PointBounds2.TowerAndLinearFormBounds
