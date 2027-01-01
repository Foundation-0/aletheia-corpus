import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open scoped BigOperators
namespace DMTwo
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (a : V → ℚ) (B : Finset V)

def mass (x : V × V) : ℚ := a x.1 * (a x.2 + if x.1 = x.2 then 1 else 0)

def total : ℚ := ∑ i ∈ B, a i

def out (i : V) : Option V := if i ∈ B then none else some i

def sig (x : V × V) : Option V × Option V := (out B x.1, out B x.2)

def fiber (x : V × V) : Finset (V × V) := Finset.univ.filter (fun y => sig B y = sig B x)

def norm (x : V × V) : ℚ := ∑ y ∈ fiber B x, mass a y

def K (x y : V × V) : ℚ := if sig B y = sig B x then mass a y / norm a B x else 0

omit [Fintype V] in
theorem mass_pos (ha : ∀ i, 0 < a i) (x : V × V) : 0 < mass a x := by
  unfold mass
  split_ifs <;> exact mul_pos (ha _) (by linarith [ha x.2])

theorem self_fiber (x : V × V) : x ∈ fiber B x := by simp [fiber]

theorem norm_pos (ha : ∀ i, 0 < a i) (x : V × V) : 0 < norm a B x := by
  unfold norm
  exact Finset.sum_pos (fun y _ => mass_pos a ha y) ⟨x, self_fiber B x⟩

theorem norm_congr {x y : V × V} (h : sig B y = sig B x) : norm a B y = norm a B x := by
  simp [norm, fiber, h]

theorem row_sum (ha : ∀ i, 0 < a i) (x : V × V) : ∑ y, K a B x y = 1 := by
  classical
  unfold K
  rw [← Finset.sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change norm a B x * (norm a B x)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (norm_pos a B ha x))

theorem balance (x y : V × V) : mass a x * K a B x y = mass a y * K a B y x := by
  by_cases h : sig B y = sig B x
  · rw [K, K, if_pos h, if_pos h.symm, norm_congr a B h]; ring
  · simp [K, h, Ne.symm h]

omit [Fintype V] in
theorem out_eq (x y : V) : out B y = out B x ↔ (x ∈ B ∧ y ∈ B) ∨ (x ∉ B ∧ y = x) := by
  unfold out
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp_all
  exact fun e => hx (e ▸ hy)

omit [Fintype V] in
theorem sig_eq (x y : V × V) : sig B y = sig B x ↔
    ((x.1 ∈ B ∧ y.1 ∈ B) ∨ (x.1 ∉ B ∧ y.1 = x.1)) ∧
    ((x.2 ∈ B ∧ y.2 ∈ B) ∨ (x.2 ∉ B ∧ y.2 = x.2)) := by
  simp [sig, out_eq]

theorem fiber_both (x : V × V) (h1 : x.1 ∈ B) (h2 : x.2 ∈ B) : fiber B x = B ×ˢ B := by
  ext y
  simp [fiber, sig_eq, h1, h2]

theorem fiber_left (x : V × V) (h1 : x.1 ∈ B) (h2 : x.2 ∉ B) : fiber B x = B ×ˢ {x.2} := by
  ext y
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, sig_eq, h1, h2, not_true_eq_false, false_and, false_or, or_false, not_false_eq_true, Finset.mem_product, Finset.mem_singleton]

theorem fiber_right (x : V × V) (h1 : x.1 ∉ B) (h2 : x.2 ∈ B) : fiber B x = {x.1} ×ˢ B := by
  ext y
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, sig_eq, h1, h2, not_true_eq_false, false_and, false_or, or_false, not_false_eq_true, Finset.mem_product, Finset.mem_singleton]

theorem fiber_neither (x : V × V) (h1 : x.1 ∉ B) (h2 : x.2 ∉ B) : fiber B x = {x} := by
  ext y
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, sig_eq, h1, h2, false_and, false_or, not_false_eq_true, true_and, Finset.mem_singleton]
  exact Prod.ext_iff.symm

omit [Fintype V] in
theorem mass_symm (x : V × V) : mass a x.swap = mass a x := by
  rcases x with ⟨i,j⟩
  by_cases h : i = j
  · subst j; rfl
  · simp [mass, h, Ne.symm h]; ring

theorem norm_both (x : V × V) (h1 : x.1 ∈ B) (h2 : x.2 ∈ B) : norm a B x = total a B * (total a B + 1) := by
  rw [norm, fiber_both B x h1 h2, Finset.sum_product]
  simp only [mass]
  calc
    _ = ∑ i ∈ B, a i * ((∑ j ∈ B, a j) + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [hi]
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem norm_left (x : V × V) (h1 : x.1 ∈ B) (h2 : x.2 ∉ B) : norm a B x = total a B * a x.2 := by
  rw [norm, fiber_left B x h1 h2, Finset.sum_product]
  simp only [Finset.sum_singleton]
  unfold total
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ x.2 := fun h => h2 (h ▸ hi)
  simp [mass, hne]

theorem norm_right (x : V × V) (h1 : x.1 ∉ B) (h2 : x.2 ∈ B) : norm a B x = a x.1 * total a B := by
  rw [norm, fiber_right B x h1 h2, Finset.sum_product]
  simp only [Finset.sum_singleton]
  unfold total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : x.1 ≠ i := fun h => h1 (h.symm ▸ hi)
  simp [mass, hne]

theorem norm_neither (x : V × V) (h1 : x.1 ∉ B) (h2 : x.2 ∉ B) : norm a B x = mass a x := by
  rw [norm, fiber_neither B x h1 h2, Finset.sum_singleton]
end DMTwo

#print axioms DMTwo.mass
#print axioms DMTwo.total
#print axioms DMTwo.out
#print axioms DMTwo.sig
#print axioms DMTwo.fiber
#print axioms DMTwo.norm
#print axioms DMTwo.K
#print axioms DMTwo.mass_pos
#print axioms DMTwo.self_fiber
#print axioms DMTwo.norm_pos
#print axioms DMTwo.norm_congr
#print axioms DMTwo.row_sum
#print axioms DMTwo.balance
#print axioms DMTwo.out_eq
#print axioms DMTwo.sig_eq
#print axioms DMTwo.fiber_both
#print axioms DMTwo.fiber_left
#print axioms DMTwo.fiber_right
#print axioms DMTwo.fiber_neither
#print axioms DMTwo.mass_symm
#print axioms DMTwo.norm_both
#print axioms DMTwo.norm_left
#print axioms DMTwo.norm_right
#print axioms DMTwo.norm_neither
