-- Every offset other than the first contributes at least one square.
theorem tail_mass (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) :
    xs.length ≤ (xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxx := Nat.mul_le_mul hx hx
    have rest := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem lut16_word (a : Nat) (xs : List Nat)
    (size : xs.length = 15) (ha : a ≤ 15) (h : ∀ x ∈ xs, 1 ≤ x) :
    1000^2*(a*a) < 969^2*(a*a + (xs.map (fun x => x*x)).sum) := by
  exact lut16_axis _ _ (Nat.mul_le_mul ha ha) (size ▸ tail_mass xs h)

#print axioms tail_mass
#print axioms lut16_word
