import Conjectures.Green12Variance.Assembly
import Conjectures.Green12Variance.Pi

/-!
# From subsets of a finite abelian group to the five-fold expectation
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
lemma expect_prod_pi [Nonempty G] (u : Fin 5 → G → ℝ) :
    𝔼 y : Fin 5 → G, ∏ j, u j (y j) = ∏ j, 𝔼 t, u j t := by
  classical
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_univ_sum (fun _ : Fin 5 => (univ : Finset G)) (fun j t => u j t),
    Fintype.piFinset_univ]
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

/-- Number of ten-tuples `(x,y)` of group elements with `xᵢ + y_j ∈ A` for `j = i, i+1, i+2`
(indices modulo five). -/
def ladderCount (A : Finset G) : ℕ :=
  (univ.filter (fun p : (Fin 5 → G) × (Fin 5 → G) =>
    ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i + 1) ∈ A ∧ p.1 i + p.2 (i + 2) ∈ A)).card

/-- The normalised indicator `f = 1_A / p`, `p = |A| / |G|`. -/
noncomputable def fA (A : Finset G) (a : G) : ℝ :=
  if a ∈ A then (Fintype.card G : ℝ) / A.card else 0

omit [AddCommGroup G] [DecidableEq G] in
lemma card_G_pos [Nonempty G] : (0 : ℝ) < Fintype.card G := by
  exact_mod_cast Fintype.card_pos

omit [AddCommGroup G] in
lemma fA_nonneg (A : Finset G) (a : G) : 0 ≤ fA A a := by
  unfold fA; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_refl _

lemma expect_fA (A : Finset G) (hA : A.Nonempty) : 𝔼 a, fA A a = 1 := by
  have hm : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact card_G_pos
  rw [Fintype.expect_eq_sum_div_card]
  unfold fA
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The product of fifteen weights. -/
noncomputable def Psi (f : G → ℝ) (x y : Fin 5 → G) : ℝ :=
  ∏ i : Fin 5, (f (x i + y i) * f (x i + y (i + 1)) * f (x i + y (i + 2)))

lemma Psi_fA (A : Finset G) (x y : Fin 5 → G) :
    Psi (fA A) x y = ((Fintype.card G : ℝ) / A.card) ^ 15 *
      (if ∀ i : Fin 5, x i + y i ∈ A ∧ x i + y (i + 1) ∈ A ∧ x i + y (i + 2) ∈ A
        then 1 else 0) := by
  set c : ℝ := (Fintype.card G : ℝ) / A.card with hc
  have h1 : ∀ i : Fin 5, fA A (x i + y i) * fA A (x i + y (i + 1)) * fA A (x i + y (i + 2)) =
      c ^ 3 * (if (x i + y i ∈ A ∧ x i + y (i + 1) ∈ A ∧ x i + y (i + 2) ∈ A)
        then 1 else 0) := by
    intro i
    unfold fA
    by_cases h1 : x i + y i ∈ A <;> by_cases h2 : x i + y (i + 1) ∈ A <;>
      by_cases h3 : x i + y (i + 2) ∈ A <;> simp [h1, h2, h3, ← hc]; ring
  unfold Psi
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_boole]
  simp only [Finset.mem_univ, forall_const]
  rw [← pow_mul]

lemma expect_Psi_count (A : Finset G) :
    𝔼 p : (Fin 5 → G) × (Fin 5 → G), Psi (fA A) p.1 p.2 =
      (ladderCount A : ℝ) * ((Fintype.card G : ℝ) / A.card) ^ 15 /
        (Fintype.card G : ℝ) ^ 10 := by
  simp only [Psi_fA]
  rw [Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, Finset.sum_boole]
  unfold ladderCount
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

omit [DecidableEq G] in
lemma Rk_rev (f : G → ℝ) (a b c : G) : Rk f a b c = Rk f c b a := by
  unfold Rk; exact expect_congr rfl (fun _ _ => by ring)

omit [DecidableEq G] in
lemma Psi_expect_y (f : G → ℝ) [Nonempty G] (x : Fin 5 → G) :
    𝔼 y : Fin 5 → G, Psi f x y = ∏ j : Fin 5, Rk f (x j) (x (j - 1)) (x (j - 2)) := by
  have e1 : ∀ y : Fin 5 → G, Psi f x y =
      ∏ j : Fin 5, (f (x j + y j) * f (x (j - 1) + y j) * f (x (j - 2) + y j)) := by
    intro y
    have s1 : ∏ i : Fin 5, f (x i + y (i + 1)) = ∏ j : Fin 5, f (x (j - 1) + y j) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin 5)) (fun j => f (x (j - 1) + y j))]
      refine Fintype.prod_congr _ _ (fun i => ?_)
      simp
    have s2 : ∏ i : Fin 5, f (x i + y (i + 2)) = ∏ j : Fin 5, f (x (j - 2) + y j) := by
      rw [← Equiv.prod_comp (Equiv.addRight (2 : Fin 5)) (fun j => f (x (j - 2) + y j))]
      refine Fintype.prod_congr _ _ (fun i => ?_)
      simp
    unfold Psi
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, s1, s2]
  simp only [e1]
  rw [expect_prod_pi (fun j t => f (x j + t) * f (x (j - 1) + t) * f (x (j - 2) + t))]
  rfl

omit [DecidableEq G] in
lemma Phi5_eq (f : G → ℝ) (a0 a1 a2 a3 a4 : G) :
    Phi5 f a0 a1 a2 a3 a4 = ∏ j : Fin 5, Rk f (![a0, a1, a2, a3, a4] j)
      (![a0, a1, a2, a3, a4] (j - 1)) (![a0, a1, a2, a3, a4] (j - 2)) := by
  unfold Phi5
  rw [Fin.prod_univ_five]
  have e : ∀ a b c, 1 + Hk f a b c = Rk f a b c := by intro a b c; unfold Hk; ring
  simp only [e]
  show _ = Rk f a0 a4 a3 * Rk f a1 a0 a4 * Rk f a2 a1 a0 * Rk f a3 a2 a1 * Rk f a4 a3 a2
  rw [Rk_rev f a0 a4 a3, Rk_rev f a1 a0 a4, Rk_rev f a2 a1 a0, Rk_rev f a3 a2 a1,
    Rk_rev f a4 a3 a2]
  ring

omit [DecidableEq G] in
lemma E5_Phi5_eq (f : G → ℝ) :
    E5 (Phi5 f) = 𝔼 x : Fin 5 → G, ∏ j : Fin 5, Rk f (x j) (x (j - 1)) (x (j - 2)) := by
  rw [expect_pi_five]
  unfold E5
  simp only [Phi5_eq]

/-- The ladder count, normalised by `p^15 N^10`, is the five-fold expectation of `∏ (1 + hᵢ)`. -/
theorem ladder_eq (A : Finset G) (hA : A.Nonempty) :
    (ladderCount A : ℝ) * ((Fintype.card G : ℝ) / A.card) ^ 15 / (Fintype.card G : ℝ) ^ 10 =
      E5 (Phi5 (fA A)) := by
  have : Nonempty G := ⟨hA.choose⟩
  rw [← expect_Psi_count, E5_Phi5_eq]
  rw [show (univ : Finset ((Fin 5 → G) × (Fin 5 → G))) = univ ×ˢ univ from
    univ_product_univ.symm, expect_product' (univ : Finset (Fin 5 → G))
    (univ : Finset (Fin 5 → G)) (fun x y => Psi (fA A) x y)]
  simp only [Psi_expect_y]

end Green12Variance
