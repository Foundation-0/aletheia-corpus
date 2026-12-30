import Door29.Pivots
import Door29.Matrix

/-! # Specialization of the pivot lemma to a nonsingular symmetric matrix -/

namespace Door25.Pivot
open Lean.Grind Semiring CommSemiring Ring
open Door25.LA

variable {K : Type} [Field K] {n : Nat}

/-- Pairing (Gx)ᵀy in the chosen dual basis. -/
def gram (G : Mat K n n) (x y : V K n) := fsum fun i => y i * mv G x i

theorem gram_axis (G : Mat K n n) (x : V K n) (i : Fin n) :
    gram G x (axis i) = mv G x i := fsum_ident i (mv G x)

theorem gram_symm (G : Mat K n n) (sym : ∀ i j, G i j = G j i) (x y : V K n) :
    gram G x y = gram G y x := by
  simp only [gram, mv, ← fsum_mul_left]
  rw [fsum_comm (fun i j => y i * (G i j * x j))]
  apply congrArg fsum
  funext j
  apply congrArg fsum
  funext i
  rw [sym i j]
  simp only [mul_comm, mul_left_comm]

theorem gram_clear (G : Mat K n n) (x : V K n) (c : K) (y z : V K n) :
    gram G (clear x c y) z = gram G x z - c * gram G y z := by
  have row (a b d : K) : a * (b - c * d) = a * b - c * (a * d) := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, mul_left_comm a c, sub_eq_add_neg]
  simp only [gram, mv, clear, row, fsum_sub, fsum_mul_left]

theorem gram_regular (G : Mat K n n) (sym : ∀ i j, G i j = G j i)
    (inv : Independent G) : Regular (gram G) where
  symm := gram_symm G sym
  row := gram_clear G
  radical x h := inv x (fun i => (gram_axis G x i).symm.trans (h i))

/-- A nonsingular symmetric eight-by-eight Gram matrix has a principal
four- or five-coordinate block and a complementary nondegenerate
annihilator parametrized by the remaining four or three coordinates. -/
theorem gram_stops (G : Mat K 8 8) (sym : ∀ i j, G i j = G j i) (inv : Independent G) :
    ∃ s : List (Fin 8), s.Nodup ∧
      ((s.length = 4 ∧ (outside s).length = 4) ∨
       (s.length = 5 ∧ (outside s).length = 3)) ∧
      Projects (gram G) s ∧ Nondegenerate (gram G) (Supported s) ∧
      Nondegenerate (gram G) (Orth (gram G) s) := by
  obtain ⟨s, nd, len, p, pr, co⟩ := split_stops (gram_regular G sym inv)
  have count := outside_length nd
  exact ⟨s, nd, by omega, p, pr, co⟩

end Door25.Pivot
