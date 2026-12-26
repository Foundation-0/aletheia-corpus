import Conjectures.Green12Variance.Skew

/-!
# Five-fold expectations and the monomial integrals
-/

open Finset
open scoped BigOperators

namespace Green12Variance

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ}

/-- The five-fold expectation over rows `a₀,…,a₄`. -/
noncomputable def E5 (F : G → G → G → G → G → ℝ) : ℝ :=
  𝔼 a0, 𝔼 a1, 𝔼 a2, 𝔼 a3, 𝔼 a4, F a0 a1 a2 a3 a4

omit [AddCommGroup G] in
lemma ex4 (F : G → G → G → G → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, F a b c d = 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 a, F a b c d := by
  rw [expect_comm]
  exact expect_congr rfl (fun b _ => ex3 (fun a c d => F a b c d))

omit [AddCommGroup G] in
lemma ex5 (F : G → G → G → G → G → ℝ) :
    𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, F a b c d e = 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, 𝔼 a, F a b c d e := by
  rw [expect_comm]
  exact expect_congr rfl (fun b _ => ex4 (fun a c d e => F a b c d e))

omit [AddCommGroup G] in
lemma E5_add (F F' : G → G → G → G → G → ℝ) :
    E5 (fun a0 a1 a2 a3 a4 => F a0 a1 a2 a3 a4 + F' a0 a1 a2 a3 a4) = E5 F + E5 F' := by
  unfold E5
  simp only [expect_add_distrib]

omit [AddCommGroup G] in
lemma E5_mul_left (c : ℝ) (F : G → G → G → G → G → ℝ) :
    E5 (fun a0 a1 a2 a3 a4 => c * F a0 a1 a2 a3 a4) = c * E5 F := by
  unfold E5
  simp only [← mul_expect]

omit [AddCommGroup G] in
lemma E5_mono (F F' : G → G → G → G → G → ℝ) (h : ∀ a0 a1 a2 a3 a4, F a0 a1 a2 a3 a4 ≤ F' a0 a1 a2 a3 a4) :
    E5 F ≤ E5 F' := by
  unfold E5
  apply expect_le_expect; intro a0 _
  apply expect_le_expect; intro a1 _
  apply expect_le_expect; intro a2 _
  apply expect_le_expect; intro a3 _
  apply expect_le_expect; intro a4 _
  exact h _ _ _ _ _

omit [AddCommGroup G] in
lemma E5_const [Nonempty G] (c : ℝ) : E5 (fun (_ _ _ _ _ : G) => c) = c := by
  unfold E5
  simp only [Fintype.expect_const]

omit [AddCommGroup G] in
/-- Rotation invariance. -/
lemma E5_rot (F : G → G → G → G → G → ℝ) :
    E5 (fun a0 a1 a2 a3 a4 => F a1 a2 a3 a4 a0) = E5 F := by
  unfold E5
  rw [ex5 (fun a0 a1 a2 a3 a4 => F a1 a2 a3 a4 a0)]

omit [AddCommGroup G] in
lemma E5_sum5 (F : G → G → G → G → G → ℝ) :
    E5 (fun a0 a1 a2 a3 a4 => F a0 a1 a2 a3 a4 + F a1 a2 a3 a4 a0 + F a2 a3 a4 a0 a1 +
      F a3 a4 a0 a1 a2 + F a4 a0 a1 a2 a3) = 5 * E5 F := by
  have r1 := E5_rot F
  have r2 := E5_rot (fun a0 a1 a2 a3 a4 => F a1 a2 a3 a4 a0)
  have r3 := E5_rot (fun a0 a1 a2 a3 a4 => F a2 a3 a4 a0 a1)
  have r4 := E5_rot (fun a0 a1 a2 a3 a4 => F a3 a4 a0 a1 a2)
  rw [E5_add, E5_add, E5_add, E5_add, r4, r3, r2, r1]
  ring

end Green12Variance
