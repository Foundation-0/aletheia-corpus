import Conjectures.Green12Spectral.Eig

/-!
# A convex splitting inequality for the fifth power of a positive part
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

theorem convex_split (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 ≤ p) :
    (max (p + q) 0) ^ 5 ≤ (A + B) ^ 4 * (p ^ 5 / A ^ 4 + (max q 0) ^ 5 / B ^ 4) := by
  have hAB : 0 < A + B := add_pos hA hB
  have key := pow5_jensen (Finset.univ : Finset (Fin 2)) (fun k => if k = 0 then A / (A + B) else B / (A + B))
    (fun k => if k = 0 then p * (A + B) / A else q * (A + B) / B)
    (fun k _ => by split_ifs <;> positivity)
    (by simp [Fin.sum_univ_two]; rw [← add_div, div_self hAB.ne'])
  simp only [Fin.sum_univ_two] at key
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false] at key
  have e1 : A / (A + B) * (p * (A + B) / A) + B / (A + B) * (q * (A + B) / B) = p + q := by
    field_simp
  rw [e1] at key
  have e2 : max (p * (A + B) / A) 0 = p * (A + B) / A := max_eq_left (by positivity)
  have e3 : max (q * (A + B) / B) 0 = max q 0 * (A + B) / B := by
    rcases le_total 0 q with h | h
    · rw [max_eq_left h, max_eq_left (by positivity)]
    · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h hAB.le) hB.le)]
      simp
  rw [e2, e3] at key
  refine key.trans (le_of_eq ?_)
  field_simp

end Green12Spectral
