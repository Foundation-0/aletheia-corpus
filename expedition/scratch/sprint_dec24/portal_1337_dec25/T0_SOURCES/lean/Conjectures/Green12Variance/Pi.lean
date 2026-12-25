import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Expectations over tuples
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [Fintype G]

lemma expect_pi_succ (n : ℕ) (F : (Fin (n + 1) → G) → ℝ) :
    𝔼 x : Fin (n + 1) → G, F x = 𝔼 a : G, 𝔼 x' : Fin n → G, F (Fin.cons a x') := by
  rw [Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => G)).symm F
    (fun p => F ((Fin.consEquiv (fun _ : Fin (n + 1) => G)) p)) (by
      intro i
      show F i = F (Fin.cons (i 0) (Fin.tail i))
      rw [Fin.cons_self_tail])]
  rw [← expect_product' univ univ (fun a x' => F (Fin.cons a x')), univ_product_univ]
  rfl

lemma expect_fin_zero (F : (Fin 0 → G) → ℝ) : 𝔼 x : Fin 0 → G, F x = F (fun i => i.elim0) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp
  exact congrArg F (Subsingleton.elim _ _)

lemma expect_pi_five (F : (Fin 5 → G) → ℝ) :
    𝔼 x : Fin 5 → G, F x =
      𝔼 a0, 𝔼 a1, 𝔼 a2, 𝔼 a3, 𝔼 a4, F ![a0, a1, a2, a3, a4] := by
  rw [expect_pi_succ]
  refine expect_congr rfl (fun a0 _ => ?_)
  rw [expect_pi_succ]
  refine expect_congr rfl (fun a1 _ => ?_)
  rw [expect_pi_succ]
  refine expect_congr rfl (fun a2 _ => ?_)
  rw [expect_pi_succ]
  refine expect_congr rfl (fun a3 _ => ?_)
  rw [expect_pi_succ]
  refine expect_congr rfl (fun a4 _ => ?_)
  rw [expect_fin_zero]
  congr 1

end Green12Variance
