import Algebra
open SchattenHankel
theorem fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
theorem fsum2 (f : Fin 2 → Q) : fsum 2 f = f 0 + f 1 := by simp [fsum]; grind
def J : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
def R : Mat 2 := fun i j => if i.val = 0 ∧ j.val = 1 then -1 else 1
theorem t1 : mul J J = zero := by
  funext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp [mul, fsum2, J, zero]
theorem t2 : ¬ Sym (mul R R) := by
  unfold Sym; intro h; have := congrFun (congrFun h 0) 1
  simp [mul, tp, fsum2, R] at this; grind
theorem t3 : mul (mul R R) (mul R R) = fun i j => if i = j then -4 else 0 := by
  funext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;> simp [mul, fsum2, R] <;> grind
